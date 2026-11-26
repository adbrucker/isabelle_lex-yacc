# The Isabelle PL DocMod Toolkit

A family of front-ends that embed programming languages into Isabelle/PIDE as *document models*:
the source text lives inside theory files, is parsed by a real grammar, is bound and (to a
language-specific degree) typed, shows up in the editor with hyperlinks, hovers and markup, and can
carry antiquotations and be evaluated or exported. All members are built with the `ml_lex_yacc`
framework in [`../Isabelle_Lex-Yacc`](../Isabelle_Lex-Yacc) (the engine, which is not itself a
member of the family) and follow the design of Isabelle/C, Version 2.0 (`C11`).

| Folder          | Language                          | Session         | Manual session     |
|-----------------|-----------------------------------|-----------------|--------------------|
| `C11/`          | C11 (Isabelle/C, Version 2.0)     | `C11`           | (inside `C11`)     |
| `occam2/`       | occam 2                           | `Occam2`        | `Occam2_Manual`    |
| `scala3/`       | Scala 3                           | `Scala3`        | `Scala3_Manual`    |
| `MicroRust/`    | MicroRust                         | `MicroRust`     | `MicroRust_Manual` |
| `AdaSpark/`     | Ada / SPARK 2014                  | `AdaSpark`      | `AdaSpark_Manual`  |
| `Golang1.27/`   | Go 1.27                           | `Golang1_27`    | `Go_Manual`        |
| `Java25/`       | Java 25                           | `Java25`        | `Java_Manual`      |
| `ARM_CortexM7/` | ARM Cortex-M7 (Thumb-2, GNU `as`) | `ARM_CortexM7`  | `ARM_Manual`       |

Each folder has its own `README.md` with the details of that front-end.

## Listings in documents

Every member registers a document antiquotation `@{X [options] "<text>"}` (`X` is `c11`, `occam2`,
`scala3`, `microrust`, `adaspark`, `go`, `java` or `arm`) that sets a fragment of its language in a
document with the layout of a program listing: keywords in the keyword style of Isabelle (and its
colour, with `xcolor`), comments in italics, the rest in the typewriter style, built from the macros
of `isabelle.sty` alone (the LaTeX package `listings` inspired it and is not used, so as not to
enlarge the LaTeX footprint). The options are

* `display` (the standard option, false by default): without it a phrase of the running text, as the
  pretty printer of the language prints the tree it has been read to; with it a block in which the
  text stands as written;
* `checking_level` (0, 1 or 2; 1 by default): 0 does not read the text, 1 reads it with the parser of
  the language (a syntax error is an error of the document), 2 also runs the analysis of the
  language, on the environment of the theory at that point (its result is dropped);
* `numbering` (a boolean, false by default): numbers the lines of a block, from fragment to fragment
  of a theory, starting from 1 again after the reset of the environment of the language
  (`reset_cenv`, `reset_oenv`, ...) and in each theory;
* `size` (`tiny`, `normal` or `large`; `normal` by default).
* `indent` and `margin`, the standard options of Isabelle (0 and 76 by default): with `display`,
  `indent` shifts the block to the right by so many blanks, and a line longer than `margin` (with the
  indent) is broken at a blank into a continuation without a number.

In the comments of a fragment the antiquotations for terms and types (`term`, `type`) are set with
the standard layout of terms and types of Isabelle; any other antiquotation is an error there. The
part common to all members is [`Doc_Listing.thy`](../Isabelle_Lex-Yacc/Doc_Listing.thy) of the engine;
a member contributes its keywords, comments and strings, and the way its parser reads the text.

## Building

Every front-end is an independent session: it reaches `LexYacc.thy` and `YaccLib.thy` of the
engine through `directories "../../Isabelle_Lex-Yacc"` and a relative import. A directory can be
claimed by one session only, so the sessions cannot share one build graph (and there is
deliberately no `ROOTS` file in this folder): build the members **one at a time**, each with its
own `-d`. From the root of the repository:

```sh
isabelle build -d The_Isabelle_PL_DocMod_Toolkit/Java25 Java25
isabelle build -d The_Isabelle_PL_DocMod_Toolkit/Java25 Java_Manual
```

Each member folder except `C11` has a `ROOTS` file that makes its manual sub-session visible to that `-d`. From
inside this folder the same builds read `isabelle build -d Java25 Java25`, as in the READMEs of the
individual front-ends. Isabelle2026 is the supported version.

The engine itself is built from the root of the repository, which has a `ROOTS` file naming it:
`isabelle build -d . Isabelle_Lex-Yacc` (never together with a member: both claim the directory of the
engine). For the moment the builds use the engine of this branch: if the AFP is registered as a
component of Isabelle, its own session `Isabelle_Lex-Yacc` clashes with this one ("Duplicate
session"), so the AFP has to be switched off while working here:
`isabelle components -x <AFP>/thys`, and `isabelle components -u <AFP>/thys` to switch it on again.
