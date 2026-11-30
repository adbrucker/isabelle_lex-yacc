# The Isabelle PL DocMod Toolkit

A family of front-ends that embed programming languages into Isabelle/PIDE as *document models*:
the source text lives inside theory files, is parsed by a real grammar, is bound and (to a
language-specific degree) typed, shows up in the editor with hyperlinks, hovers and markup, and can
carry antiquotations and be evaluated or exported. All members are built with the `ml_lex_yacc`
framework, the AFP entry `Isabelle_Lex-Yacc` (the engine, which is not itself a member of the
family), through the adapter in [`Base`](Base), and follow the design of Isabelle/C, Version 2.0
(`C11`).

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
| `bibtex2html/`  | BibTeX databases, to HTML         | `Bibtex2html`   | (README only)      |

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
part common to all members is [`Doc_Listing.thy`](Base/Doc_Listing.thy) of the base session;
a member contributes its keywords, comments and strings, and the way its parser reads the text.

## The base session and the adapter

The members are sub-sessions of `PL_DocMod_Base` ([`Base`](Base)), itself a sub-session of the
AFP's `Isabelle_Lex-Yacc`, used unchanged. The base holds what the members share:

* `LexYacc_State.thy`, the **adapter**. The members' parsers are *re-entrant*: every parse has a
  state object of its own (`Lex_yacc_state`), handed to the lexer and the parser as their `%arg`,
  so that Isabelle can check any number of parses in parallel. The AFP's `ml_lex_yacc` has no such
  variant yet, and a command cannot be redefined, so the adapter adds `Lex_yacc_state` and a
  command of its own, `ml_lex_yacc_state` - `ml_lex_yacc` with the state wired in (same
  specification blocks, the options `verbose`, `no_reflect`, `no_linking`, `lex_only`,
  `yacc_only`; not `expert`). Its code is a literal copy of a patch for the engine
  (`Lex_yacc_state` in `YaccLib.thy` and an option `[state]` of `ml_lex_yacc` in `LexYacc.thy`,
  on the branch `parse-state` of this repository). The limits: the copy of the generator
  (`MlLexYacc.generate`) has to follow changes of the engine, and generation - not parsing - runs
  under the engine's global lock, as for `ml_lex_yacc`. Once the patch is in the AFP, the adapter
  shrinks to `ml_lex_yacc_state` as a synonym of `ml_lex_yacc [state]`.
  `LexYacc_State_Calc.thy` and `LexYacc_State_Tests.thy` test it, with parallel parses.
* `Doc_Listing.thy`, the language-independent part of the document antiquotations (above), and
  its tests `Doc_Listing_Tests.thy`.

## Building

[`ROOTS`](ROOTS) in this folder lists the base and the members (the member folders list
their manual sub-sessions in their own `ROOTS`), so one `-d` reaches every session. The AFP must be
registered as a component of Isabelle (`isabelle components -u <AFP>/thys`). From this folder:

```sh
isabelle build -d . PL_DocMod_Base
isabelle build -d . Java25
isabelle build -d . Java_Manual
```

and in the same way for the other sessions in the table above. Isabelle2026 is the supported
version.

The engine of this repository, `../Isabelle_Lex-Yacc`, is the AFP entry with the patch above; it
is built from the root of the repository, which has a `ROOTS` file naming it:
`isabelle build -d . Isabelle_Lex-Yacc`. Its session name is the AFP's, so that build needs the AFP
switched off (`isabelle components -x <AFP>/thys`).
