# Files from PaperLib

The 88 Lean files in this folder are not part of our work. They are copied from
[PaperLib](https://github.com/google-deepmind/formal-papers), by The Formal Papers Authors, at commit
`a83cc06f548cf3e81555fba2de928e8d66fbe8e5`. PaperLib is under the Apache License 2.0; see [`LICENSE`](LICENSE).

The Lean files are byte for byte the same as in PaperLib, with the same paths and module names. They are the files that
the proof imports, directly or through other PaperLib files.

They are copied, and not required as a Lake package, because PaperLib as a whole imports more than eleven thousand files
of Tau Ceti. Palomar's verifier then builds all of Tau Ceti, and runs out of memory.
