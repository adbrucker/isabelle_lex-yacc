(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory AdaSpark_Listing_Tests
  imports AdaSpark_Cmd_Tests
begin

section\<open>Tests of the Document Antiquotation \<open>@{adaspark}\<close>\<close>

text\<open>
  The antiquotation is evaluated as a document is made: the tests ask the document system for the
  output of a piece of text with the antiquotation, and look at its LaTeX source. They are the same
  for all front-ends: the inline and the displayed form, the numbering (which goes on from one
  fragment to the next and starts again with a new epoch, as \<open>reset_*env\<close> makes one), the
  three checking levels, the sizes, a term antiquotation in a comment, and the errors.
  The theory imports the command tests to keep the theories of this session in one sequence.
\<close>

ML\<open>
local
  fun output thy txt =
    Doc_Listing.latex_source
      (Document_Output.output_document (Proof_Context.init_global thy) {markdown = false}
        (Input.string txt))
  val source = output \<^theory>
  fun fails txt = (source txt; false) handle ERROR _ => true
  fun has sub s = String.isSubstring sub s
  fun count sub s =
    let
      fun loop ss n =
        (case Substring.position sub ss of
           (_, rest) =>
             if Substring.isEmpty rest then n
             else loop (Substring.triml (size sub) rest) (n + 1))
    in loop (Substring.full s) 0 end
  fun assert msg b = if b then () else error ("adaspark listing test: " ^ msg)

  (* the numbers of the lines of a listing *)
  fun numbers s =
    let
      val key = "\\makebox[2.2em][r]{\\tiny\\upshape "
      fun loop str acc =
        (case Substring.position key (Substring.full str) of
           (_, rest) =>
             if Substring.isEmpty rest then rev acc
             else
               let
                 val after = Substring.triml (size key) rest
                 val digits = Substring.string (Substring.takel Char.isDigit after)
               in loop (Substring.string (Substring.dropl Char.isDigit after))
                    (case Int.fromString digits of SOME k => k :: acc | NONE => acc) end)
    in loop s [] end

  fun ant opts txt = "@{adaspark" ^ opts ^ " " ^ Symbol.open_ ^ txt ^ Symbol.close ^ "}"
  val prog = "function Inc (N : Integer) return Integer is\nbegin\n   return N + 1; -- inc\nend Inc;"
  val two = ant " [display, numbering]" prog
  val inline = source "@{adaspark \<open>(A + B) * C\<close>}"
  val block = source (ant " [display, numbering, size=large]" prog)
  val nlines = length (String.fields (fn c => c = #"\n") prog)
in
  val _ = assert "inline" (has "\\isatt{" inline andalso not (has "\\begin{isabellett}" inline))
  val _ = assert "display" (has "\\begin{isabellett}" block andalso has "\\large" block)
  val _ = assert "keyword" (has "\\isalistingkeyword{function}" block)
  val _ = assert "comment" (has "\\isalistingcomment{" block)
  val _ = assert "numbers" (numbers block = List.tabulate (nlines, fn i => hd (numbers block) + i))

  (* the numbering goes on from one listing to the next, and starts again with a new epoch *)
  val first = numbers (source two)
  val second = numbers (source (ant " [display, numbering, checking_level=0]" (prog ^ "\n" ^ prog)))
  val _ = assert "numbering goes on" (hd second = List.last first + 1)
  val _ = assert "same listing, same numbers" (numbers (source two) = first)
  val _ = assert "new epoch" (hd (numbers (output (Doc_Listing.new_epoch \<^theory>) two)) = 1)

  (* no numbers without the option or without display *)
  val _ = assert "no numbers" (null (numbers (source (ant " [display]" prog))))
  val _ = assert "no numbers inline"
            (null (numbers (source "@{adaspark [numbering] \<open>(A + B) * C\<close>}")))

  (* level 0 reads nothing, level 2 reads and analyses *)
  val _ = assert "level 0" (has "\\isatt{" (source "@{adaspark [checking_level=0] \<open>function ( ; ;\<close>}"))
  val _ = assert "level 1 fails" (fails "@{adaspark \<open>function ( ; ;\<close>}")
  val _ = assert "level 2 fails" (fails "@{adaspark [checking_level=2] \<open>function ( ; ;\<close>}")
  val _ = assert "level 2" (has "\\begin{isabellett}"
            (source (ant " [display, checking_level=2]" prog)))

  (* the sizes *)
  val _ = assert "tiny" (has "\\tiny " (source "@{adaspark [size=tiny] \<open>(A + B) * C\<close>}"))
  val _ = assert "normal"
            (not (has "\\tiny " (source "@{adaspark [size=normal] \<open>(A + B) * C\<close>}")))

  (* a term in a comment is set as Isabelle sets terms, any other antiquotation is an error *)
  val _ = assert "term" (has "\\isa{"
            (source (ant " [display]" "--@ term \<open>(8::nat) * 4\<close>\nfunction Inc (N : Integer) return Integer is\nbegin\n   return N + 1; -- inc\nend Inc;")))
  val _ = assert "unsupported antiquotation"
            (fails (ant " [display]" "--@ ML \<open>1\<close>\nfunction Inc (N : Integer) return Integer is\nbegin\n   return N + 1; -- inc\nend Inc;"))
  val _ = assert "level 0 sees no antiquotations"
            (not (fails (ant " [display, checking_level=0]" "--@ ML \<open>1\<close>\nfunction Inc (N : Integer) return Integer is\nbegin\n   return N + 1; -- inc\nend Inc;")))

  (* indent and margin, the standard options: a shift of the block, and lines broken at the
     margin (into continuations without numbers) *)
  val _ = assert "indent" (has "\\leftskip=\\dimexpr 6" (source (ant " [display, indent=6]" prog)))
  val _ = assert "no indent inline" (not (has "leftskip" (source (ant " [indent=6]" prog))))
  val narrow = source (ant " [display, numbering, margin=10]" prog)
  val _ = assert "margin"
            (count "\\isanewline" narrow > count "\\isanewline" (source (ant " [display]" prog))
             andalso length (numbers narrow) = nlines)

  (* bad options *)
  val _ = assert "level 3" (fails "@{adaspark [checking_level=3] \<open>(A + B) * C\<close>}")
  val _ = assert "size" (fails "@{adaspark [size=huge] \<open>(A + B) * C\<close>}")
  val _ = assert "level" (fails "@{adaspark [checking_level=x] \<open>(A + B) * C\<close>}")
end
\<close>

text\<open>The same, as a reader of the document sees it: @{adaspark \<open>(A + B) * C\<close>} inline, and

  @{adaspark [display, numbering] \<open>function Inc (N : Integer) return Integer is
begin
   return N + 1; -- inc
end Inc;\<close>}

  or, as an inline phrase with a keyword (as the pretty printer of the language prints it, where
  the tree has one): @{adaspark [checking_level=0] \<open>function\<close>}.\<close>

end
