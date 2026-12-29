//! Do numbered blocks of work in parallel and write the results so that a stopped run can go on.
//!
//! The output of a block is written in one piece and is followed by a line `#block NUMBER done ...`.
//! When a run starts with an existing output file, everything after the last such line is removed,
//! and the blocks that have their line are not done again. Blocks are written in the order in which
//! they finish.

use std::collections::HashSet;
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::sync::mpsc::{channel, sync_channel};
use std::sync::Mutex;

/// Where the results go.
pub struct Output {
    file: Option<File>,
    done: HashSet<usize>,
}

impl Output {
    /// Write to standard output. Such a run cannot be continued, and has no `#` lines.
    pub fn standard() -> Output {
        Output { file: None, done: HashSet::new() }
    }

    /// Write to a file, and continue it if it exists. `task` describes the work in one line; a file
    /// that was started for a different task is refused.
    pub fn file(path: &str, task: &str) -> Result<Output, String> {
        let explain = |e: io::Error| format!("{path}: {e}");
        let mut file =
            OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path).map_err(explain)?;
        let mut content = Vec::new();
        file.read_to_end(&mut content).map_err(explain)?;
        let first_line = format!("#task {task}\n");
        let mut keep = 0;
        let mut done = HashSet::new();
        if content.contains(&b'\n') {
            if !content.starts_with(first_line.as_bytes()) {
                return Err(format!("{path} exists and was not written by this task: {task}"));
            }
            let mut end = 0;
            for line in content.split_inclusive(|&b| b == b'\n') {
                end += line.len();
                if end == first_line.len() {
                    keep = end;
                }
                if let (Some(rest), true) = (line.strip_prefix(b"#block "), line.ends_with(b"\n")) {
                    let number = String::from_utf8_lossy(rest).split(' ').next().and_then(|w| w.parse().ok());
                    done.insert(number.ok_or_else(|| format!("{path} holds a `#block` line without a number"))?);
                    keep = end;
                }
            }
        }
        file.set_len(keep as u64).map_err(explain)?;
        file.seek(SeekFrom::Start(keep as u64)).map_err(explain)?;
        if keep == 0 {
            file.write_all(first_line.as_bytes()).map_err(explain)?;
        }
        Ok(Output { file: Some(file), done })
    }

    /// The blocks that an earlier run has finished.
    pub fn done(&self) -> &HashSet<usize> {
        &self.done
    }

    /// Do all blocks that are not done yet.
    ///
    /// `blocks` gives the number and the input of every block and runs in the calling thread. Each of
    /// the `threads` workers makes itself a tool with `prepare` (a place for reusable memory), and
    /// `work` appends the results of a block to a text and returns a summary for its `#block` line.
    pub fn run<B: Send, T>(
        self,
        threads: usize,
        blocks: impl Iterator<Item = (usize, B)>,
        prepare: impl Fn() -> T + Sync,
        work: impl Fn(&mut T, usize, B, &mut Vec<u8>) -> String + Sync,
    ) -> io::Result<()> {
        let Output { file, done } = self;
        // The queue is short, so the reader does not get far ahead of the workers.
        let (give, take) = sync_channel::<(usize, B)>(2 * threads);
        let take = Mutex::new(take);
        let (report, results) = channel::<(usize, Vec<u8>, String)>();
        std::thread::scope(|scope| {
            for _ in 0..threads {
                let report = report.clone();
                let (take, prepare, work) = (&take, &prepare, &work);
                scope.spawn(move || {
                    let mut tool = prepare();
                    loop {
                        let next = take.lock().unwrap().recv();
                        let Ok((number, block)) = next else { break };
                        let mut text = Vec::new();
                        let summary = work(&mut tool, number, block, &mut text);
                        if report.send((number, text, summary)).is_err() {
                            break;
                        }
                    }
                });
            }
            drop(report);
            let writer = scope.spawn(move || -> io::Result<()> {
                let mut file = file;
                for (number, mut text, summary) in results {
                    match &mut file {
                        Some(file) => {
                            writeln!(text, "#block {number} done {summary}")?;
                            file.write_all(&text)?;
                        }
                        None => io::stdout().write_all(&text)?,
                    }
                }
                io::stdout().flush()
            });
            for block in blocks {
                // A failed send means that all workers have ended.
                if !done.contains(&block.0) && (writer.is_finished() || give.send(block).is_err()) {
                    break;
                }
            }
            drop(give);
            writer.join().expect("the writing thread failed")
        })
    }
}
