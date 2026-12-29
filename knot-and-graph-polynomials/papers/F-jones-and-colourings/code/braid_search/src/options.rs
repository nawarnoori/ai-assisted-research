//! Reading the command line, shared by the programs.

/// The arguments that have not been used yet.
pub struct Options {
    rest: Vec<String>,
    usage: &'static str,
}

impl Options {
    /// Take the command line. With --help or -h, or without any argument, the help text is printed.
    pub fn from_command_line(usage: &'static str) -> Options {
        let rest: Vec<String> = std::env::args().skip(1).collect();
        if rest.is_empty() || rest.iter().any(|a| a == "--help" || a == "-h") {
            print!("{usage}");
            std::process::exit(0);
        }
        Options { rest, usage }
    }

    /// Print a message and end the program.
    pub fn fail(&self, message: &str) -> ! {
        let _ = self.usage;
        eprintln!("error: {message}\nRun the program with --help to see how it is used.");
        std::process::exit(2)
    }

    /// Is this option without a value present?
    pub fn flag(&mut self, name: &str) -> bool {
        let place = self.rest.iter().position(|a| a == name);
        place.map(|i| self.rest.remove(i)).is_some()
    }

    /// The value that follows this option.
    pub fn value(&mut self, name: &str) -> Option<String> {
        let i = self.rest.iter().position(|a| a == name)?;
        if i + 1 == self.rest.len() {
            self.fail(&format!("{name} needs a value"));
        }
        self.rest.remove(i);
        Some(self.rest.remove(i))
    }

    /// The number that follows this option.
    pub fn number(&mut self, name: &str) -> Option<usize> {
        let text = self.value(name)?;
        Some(text.parse().unwrap_or_else(|_| self.fail(&format!("{name} needs a whole number, not `{text}`"))))
    }

    /// Everything must have been used by now.
    pub fn finish(self) {
        if let Some(argument) = self.rest.first() {
            self.fail(&format!("the argument `{argument}` is not known"));
        }
    }
}

/// Read braid letters from text. Everything except digits and minus signs separates letters.
pub fn parse_word(text: &str) -> Result<Vec<i32>, String> {
    text.split(|c: char| !c.is_ascii_digit() && c != '-')
        .filter(|w| !w.is_empty())
        .map(|w| w.parse().map_err(|_| format!("`{w}` is not a braid letter")))
        .collect()
}
