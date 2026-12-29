# Running a long job on shared machines without disturbing them

These scripts run a job that consists of many independent parts on one or more Linux machines that also do other work. They run at the lowest priority, give way
as soon as the machine is busy, stop by themselves, and lose no finished part. They change nothing outside their own folder and need no special rights.
**Use them only on machines whose owner has agreed.**

| File | What it is |
|---|---|
| `job.conf` | what is computed: the program, its arguments, a name; and what the program must be able to do |
| `assignment.txt` | for each machine the number of processes and the number of the first one; the names `HOST1`, ... are placeholders |
| `run-job.sh` | starts one machine's processes and watches the machine |
| `stop-job.sh` | ends the processes of the folder in which it lies, and no others |
| `print-commands.sh` | prints the commands to copy, start, check, stop, collect and merge. It connects to no machine |
| `rehearsal.sh` | a test on this machine only, about two minutes on at most four cores |

## Use

1. Build the programs so that they need no libraries on the other machines: `(cd ../circle-graphs && ./build.sh portable)`.
2. Copy `homology` (or another program) and `merge` from `../circle-graphs/bin/` into this folder. Edit `job.conf` and `assignment.txt`.
3. Run `./rehearsal.sh`.
4. Run `./print-commands.sh`, read the lines, and run them yourself.
5. The job is complete only if the last line of `merge` says COMPLETE. It checks that every part is there exactly once and that all parts belong to the same search.

The parts are divided by their number: process p of N does the parts p, p + N, p + 2N, and so on. If a machine drops out, start its processes elsewhere with the same numbers, using its output files if they can be saved.
Two running processes must never write to the same file; the programs of `../circle-graphs` refuse this.

## What the watchdog does

Once a second `run-job.sh` measures how many cores the other programs on the machine use. It lets a worker run only while the reserved cores would still be free, and pauses the others at once.
The limits can be set in `job.conf` or in the environment.

| Limit | Value | Reason |
|---|---|---|
| RESERVE_CORES (argument) | 2 in the examples | so many cores stay free for sudden work of others |
| `LOAD_PERCENT` | 120 | the job stops for good if the 5-minute load average is above 120% of the number of cores. The load counts waiting programs too, and our own workers are part of it, so a full machine is near 100%. More than that for minutes means that work is queueing. Use 100 to be stricter |
| `FAR_OVER_PERCENT`, `FAR_OVER_SECONDS` | 200, 60 | stops within a minute when the 1-minute load average is above twice the number of cores, without waiting for the 5-minute average |
| `MIN_AVAILABLE_GB` | 6 | stops before the machine runs out of memory. Lower it on small machines |
| `QUIET_SECONDS` | 5 | a paused worker is let go again only after five quiet seconds, one at a time, so that the job does not switch on and off all the time |
| `MEMORY_MB` | 1024 | largest address space of one worker; the programs here need a few megabytes up to rank 9 |
| `MAX_DAYS` | 4 | a forgotten job ends by itself |

When a limit is passed, the script stops all workers and leaves a file `gave-up` with the reason. It does not start again by itself.

- The workers have the lowest priority (`nice 19`) and the scheduling class "idle".
- If the watchdog is killed without warning, the workers end after their current part. A worker that was paused at that moment stays paused until `stop-job.sh` is run.
- `run-job.sh` refuses to start twice in one folder, or beside another `run-job.sh` of the same user, because two watchdogs would pause each other's workers.
- `stop-job.sh` ends a process only if its name, its user and its folder agree.

## What was tested

`rehearsal.sh` lets two folders stand for two machines. It checks a refused second start, `stop-job.sh`, a watchdog that is killed, an output line that was cut, a time limit, carrying on, and the limit for the load.
Finally it compares all lines with a run without interruptions. It passed on 25 December 2026. It needs a machine that is mostly idle, because the watchdog pauses the workers while other programs use the cores. Pausing for other programs is taken unchanged from the project's scripts and has no test of its own here. The printed `ssh` and `scp` commands were not run.

The scripts are a general version of those with which the project ran its searches for Paper C (end coefficients) on shared machines.
