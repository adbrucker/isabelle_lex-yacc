(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory BibTeX_Env
  imports BibTeX_Ast
begin

section\<open>The Environment of BibTeX Databases\<close>

text\<open>
  \<open>benv\<close>, the BibTeX counterpart of \<open>cenv\<close>, \<open>renv\<close>, \<open>\<dots>\<close> of the other members, kept in the
  theory's context. A BibTeX database has two name spaces, both case-insensitive:
  \<^item> the \<^emph>\<open>string definitions\<close> (macros) \<^verbatim>\<open>@string{name = value}\<close>, initially the month
    abbreviations \<^verbatim>\<open>jan\<close> \<open>\<dots>\<close> \<^verbatim>\<open>dec\<close> of the standard styles;
  \<^item> the \<^emph>\<open>keys\<close> of the entries, used by \<^verbatim>\<open>crossref\<close> (and by \<^verbatim>\<open>\cite\<close>, outside of BibTeX).
  Unlike a program, a database accumulates: the entries of every \<open>bibtex\<close> and \<open>bibtex_load\<close> stay in
  \<open>benv\<close> (in the order they were read), and \<open>bibtex2html\<close> by default turns all of them into a page.
  \<open>reset_benv\<close> empties it again.
\<close>

ML\<open>
structure BEnv = struct

type pos = Position.T

type 'a type_antiq_fun0 =
  'a * pos BibTeX_Ast.root * int -> (string * pos) -> Context.generic -> Context.generic

datatype benv = mk of {strings : (pos * pos BibTeX_Ast.value) Symtab.table,
                       entries : (pos * pos BibTeX_Ast.object) Symtab.table,
                       order : string list,
                       preambles : pos BibTeX_Ast.value list,
                       bib_antiq : (benv type_antiq_fun0) Symtab.table,
                       units : int}
  \<comment> \<open>\<open>strings\<close> and \<open>entries\<close> are keyed by the lower-case name; \<open>order\<close> lists the keys of the
      entries, newest first; \<open>units\<close> numbers the stored databases.\<close>

type type_antiq_fun = benv type_antiq_fun0

fun lift_theory_antiq
  (f : 'a * pos BibTeX_Ast.root * int -> (string * pos) -> theory -> theory)
    : 'a * pos BibTeX_Ast.root * int -> (string * pos) -> Context.generic -> Context.generic =
  fn args => fn body => Context.mapping (f args body) (Local_Theory.background_theory (f args body))

val months =
  [("jan", "January"), ("feb", "February"), ("mar", "March"), ("apr", "April"), ("may", "May"),
   ("jun", "June"), ("jul", "July"), ("aug", "August"), ("sep", "September"),
   ("oct", "October"), ("nov", "November"), ("dec", "December")]

val predefined_strings =
  fold (fn (abbrev, name) =>
          Symtab.update (abbrev,
            (Position.none, [BibTeX_Ast.Braced (name, BibTeX_Ast.OnlyPos Position.none)])))
    months Symtab.empty

val empty_benv =
  mk {strings = predefined_strings, entries = Symtab.empty, order = [], preambles = [],
      bib_antiq = Symtab.empty, units = 0}

(* Merging must not reset to empty (Isabelle forks and merges theory state during editing, see
   the note on "merge_cenv" in C11_Env.thy); "units" takes the larger counter, so that a merge
   cannot re-issue a key of "Ast_Store". *)
fun merge_benv (mk {strings = s1, entries = e1, order = o1, preambles = p1, bib_antiq = a1,
                    units = u1},
                mk {strings = s2, entries = e2, order = o2, preambles = p2, bib_antiq = a2,
                    units = u2}) =
  mk {strings = Symtab.merge (K true) (s1, s2),
      entries = Symtab.merge (K true) (e1, e2),
      order = Library.merge (op =) (o1, o2),
      preambles = Library.merge (op =) (p1, p2),
      bib_antiq = Symtab.merge (K true) (a1, a2),
      units = Int.max (u1, u2)}

structure Env = Generic_Data
  (type T = benv
   val empty = empty_benv
   val merge = merge_benv)

structure Ast_Store = Generic_Data
  (type T = (Position.T BibTeX_Ast.root) Symtab.table
   val empty = Symtab.empty
   val merge = Symtab.merge (K true))

structure Source_Store = Generic_Data
  (type T = string Symtab.table
   val empty = Symtab.empty
   val merge = Symtab.merge (K true))

val get = Env.get
val put = Env.put

fun ast_store_key thy unit_no = Context.theory_name {long = false} thy ^ "#" ^ Int.toString unit_no

fun store_root (root : Position.T BibTeX_Ast.root) (text : string) thy =
  let
    val mk {strings, entries, order, preambles, bib_antiq, units} = get (Context.Theory thy)
    val key = ast_store_key thy units
    val benv' = mk {strings = strings, entries = entries, order = order, preambles = preambles,
                    bib_antiq = bib_antiq, units = units + 1}
    val thy' = thy
      |> Context.theory_map (put benv')
      |> Context.theory_map (Ast_Store.map (Symtab.update (key, root)))
      |> Context.theory_map (Source_Store.map (Symtab.update (key, text)))
  in (key, thy') end

fun get_ast key thy = Symtab.lookup (Ast_Store.get (Context.Theory thy)) key
fun get_source key thy = Symtab.lookup (Source_Store.get (Context.Theory thy)) key

fun store_antiq (name, antiq_fun) thy =
  let
    val mk {strings, entries, order, preambles, bib_antiq, units} = get (Context.Theory thy)
    val benv' = mk {strings = strings, entries = entries, order = order, preambles = preambles,
                    bib_antiq = Symtab.update (name, antiq_fun) bib_antiq, units = units}
  in Context.theory_map (put benv') thy end

fun get_antiq name thy =
  let val mk {bib_antiq, ...} = get (Context.Theory thy) in Symtab.lookup bib_antiq name end

(* The entries, oldest first, and the string definitions, as the HTML generator needs them. *)
fun entries_of (mk {entries, order, ...}) =
  map_filter (fn k => Option.map #2 (Symtab.lookup entries k)) (rev order)
fun strings_of (mk {strings, ...}) = strings
fun lookup_entry (mk {entries, ...}) key =
  Option.map #2 (Symtab.lookup entries (BibTeX_Ast.canonical key))

(* The semantic-backend hook, as in the other members: run at the end of every "bibtex" and
   "bibtex_load" on the parsed root and the theory it has been stored into. *)
type backend = pos BibTeX_Ast.root -> theory -> theory

structure Backend = Generic_Data
  (type T = backend option
   val empty = NONE
   val merge = fn (a, b) => if is_some a then a else b)

fun get_backend thy : backend = the_default (K I) (Backend.get (Context.Theory thy))
fun set_backend (f : backend) = Context.theory_map (Backend.put (SOME f))

(* "set_benv_default"/"reset_benv" (BibTeX.thy), as in the other members. *)
structure Default_Env = Generic_Data
  (type T = benv option
   val empty = NONE
   val merge = fn (a, b) => if is_some a then a else b)

fun set_benv_default thy =
  Context.theory_map (Default_Env.put (SOME (get (Context.Theory thy)))) thy

(* The counter of the stored databases is kept: a reset must not re-issue a key of "Ast_Store". *)
fun reset_benv thy =
  let
    val mk {units, ...} = get (Context.Theory thy)
    val mk {strings, entries, order, preambles, bib_antiq, ...} =
      (case Default_Env.get (Context.Theory thy) of SOME e => e | NONE => empty_benv)
    val benv = mk {strings = strings, entries = entries, order = order, preambles = preambles,
                   bib_antiq = bib_antiq, units = units}
  in Context.theory_map (put benv) thy end

end
\<close>

end
