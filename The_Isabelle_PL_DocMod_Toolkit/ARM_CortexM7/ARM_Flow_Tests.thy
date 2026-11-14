(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * This is an LLM-generated replication of the Isabelle/C version 2 design to
 * the programming language ARM Thumb-2 assembly (Cortex-M7). It provides an efficient
 * parser for ARM assembly, deeply integrated into the Isabelle/PIDE document model,
 * allowing external files as well as in-theory code-snippets which are
 * transparent to the underlying theory. It provides an API for the generated
 * AST’s, and an API to hook up semantic backends that compile these AST’s to
 * theory extensions in Isabelle/HOL. Members of the family come with a
 * ARM-specific antiquotation mechanism allowing programmable links to the
 * semantic backends as necessary for support of program-annotations with HOL
 * formulas.
 *
 * This session is part of the Isabelle Programming Language Toolkit
 * (Isabelle/PLTk). The generation has been done with Claude Sonnet 5.5; while
 * the replicants come with a detailed (generated) test-suite for ARM assembly, I
 * expect that human users might find errors or inconsistencies; experience
 * reports and comments are therefore welcomed. The concrete and abstract
 * syntax, being generated from Isabelle/LexYacc specifications, should be easy
 * to modify and adapt.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 *
 * * Redistributions of source code must retain the above copyright notice, this
 *
 * * Redistributions in binary form must reproduce the above copyright notice,
 *   this list of conditions and the following disclaimer in the documentation
 *   and/or other materials provided with the distribution.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
 * AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
 * ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
 * LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
 * CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
 * SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
 * INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
 * CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
 * ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
 * POSSIBILITY OF SUCH DAMAGE.
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)


theory ARM_Flow_Tests
  imports ARM_Flow ARM_Cmd_Tests
begin

section\<open>Tests of the Register Define-Use Analysis\<close>

text\<open>
  Each test is a program of a few lines and the expected result of the analysis: for each read of a
  register, its line, the register and the lines of the instructions that may have written the
  value (\<open>0\<close> is the value at an entry, \<open>-1\<close> a value that no one has written); or, for each
  write, the lines of the reads. The lines are counted from 1 in the program of the test.
\<close>

ML\<open>
val flow_pos = Position.put_id "4711" Position.start

fun flow_of lines =
  let
    val text = String.concatWith "\n" lines ^ "\n"
    val source = Input.source false text (flow_pos, flow_pos)
    val root = the (ARM_Parse.parse_quiet ARM_Parse.Entry_File @{context} source)
  in the (ARM_Flow.analyse_root root) end

fun show_triples ts =
  String.concatWith "; "
    (map (fn (l, r, ds) => Int.toString l ^ " " ^ r ^ " <- " ^ String.concatWith "," (map Int.toString ds)) ts)

fun flow_check name get lines expected =
  let
    val got = (get (flow_of lines)) handle ERROR m => (fail ("EXCEPTION in " ^ name ^ ": " ^ m); [])
  in
    if got = expected then writeln ("OK: " ^ name)
    else fail ("FAILED: " ^ name ^ "\n  expected: " ^ show_triples expected ^ "\n  got:      " ^ show_triples got)
  end

fun reach name lines exp = flow_check name ARM_Flow.reaching lines exp
fun reach_flags name lines exp = flow_check name ARM_Flow.reaching_flags lines exp
fun readers name lines exp = flow_check name ARM_Flow.readers lines exp
\<close>

subsection\<open>Reaching definitions\<close>

ML\<open>
val _ = reach "a straight line" ["mov r0, #1", "mov r1, #2", "add r2, r0, r1"]
  [(3, "r0", [1]), (3, "r1", [2])]
val _ = readers "the readers of a straight line" ["mov r0, #1", "mov r1, #2", "add r2, r0, r1"]
  [(1, "r0", [3]), (2, "r1", [3]), (3, "r2", [])]
val _ = reach "two operands: the destination is read" ["mov r0, #1", "mov r1, #2", "add r0, r1"]
  [(3, "r0", [1]), (3, "r1", [2])]
val _ = reach "a conditional write keeps the older definition"
  ["mov r0, #1", "cmp r1, #0", "moveq r0, #2", "mov r2, r0"]
  [(2, "r1", [0]), (4, "r0", [1, 3])]
val _ = reach_flags "a condition reads the flags"
  ["mov r0, #1", "cmp r1, #0", "moveq r0, #2", "mov r2, r0"]
  [(3, "Z", [2])]
val _ = reach "a loop" ["mov r0, #10", "loop:", "subs r0, r0, #1", "bne loop", "bx lr"]
  [(3, "r0", [1, 3]), (5, "lr", [0])]
val _ = reach_flags "the flags of a loop" ["mov r0, #10", "loop:", "subs r0, r0, #1", "bne loop", "bx lr"]
  [(4, "Z", [3])]
val _ = reach "a numeric label" ["mov r0, #3", "1:", "subs r0, r0, #1", "bne 1b"]
  [(3, "r0", [1, 3])]
val _ = reach "a call redefines r0-r3, not r4" ["mov r0, #1", "mov r4, #2", "bl f", "add r1, r0, r4"]
  [(4, "r0", [3]), (4, "r4", [2])]
val _ = reach "a call redefines lr" ["bl f", "bx lr"] [(2, "lr", [1])]
val _ = reach "r12 is not defined at an entry" ["add r0, r12, #1", "bx lr"]
  [(1, "r12", [~1]), (2, "lr", [0])]
val _ = reach "an alias denotes its register" ["acc .req r4", "mov acc, #1", "add r0, acc, acc"]
  [(3, "r4", [2]), (3, "r4", [2])]
val _ = reach "post-indexing writes the base" ["mov r1, #0", "ldr r0, [r1], #4", "ldr r2, [r1]"]
  [(2, "r1", [1]), (3, "r1", [2])]
val _ = reach "pre-indexing with write-back" ["mov r1, #0", "ldr r0, [r1, #4]!", "ldr r2, [r1]"]
  [(2, "r1", [1]), (3, "r1", [2])]
val _ = reach "push reads, pop writes" ["push {r4, lr}", "mov r4, #1", "pop {r4, pc}"]
  [(1, "r4", [0]), (1, "lr", [0])]
val _ = readers "a pop is read by the return" ["push {r4, lr}", "mov r4, #1", "pop {r4, pc}"]
  [(2, "r4", []), (3, "r4", [3])]
val _ = reach_flags "an IT block" ["cmp r0, #0", "it eq", "moveq r1, #1", "mov r2, r1"]
  [(2, "Z", [1]), (3, "Z", [1])]
val _ = reach "an IT block, registers" ["cmp r0, #0", "it eq", "moveq r1, #1", "mov r2, r1"]
  [(1, "r0", [0]), (4, "r1", [0, 3])]
val _ = reach "a double register is two single registers"
  ["vmov.f64 d0, d1", "vadd.f32 s2, s0, s1"]
  [(1, "s2", [0]), (1, "s3", [0]), (2, "s0", [1]), (2, "s1", [1])]
val _ = reach "a jump table"
  ["mov r1, #0", "tbb [pc, r0]", ".Lt:", ".byte (.La-.Lt)/2, (.Lb-.Lt)/2", ".La:", "mov r1, #1",
   "b .Ld", ".Lb:", "mov r1, #2", ".Ld:", "add r2, r1, r1"]
  [(2, "r0", [0]), (11, "r1", [6, 9]), (11, "r1", [6, 9])]
val _ = reach "functions are entries"
  [".type f, %function", "f:", "add r0, r0, r1", "bx lr", ".type g, %function", "g:",
   "mov r0, r2", "bx lr"]
  [(3, "r0", [0]), (3, "r1", [0]), (4, "lr", [0]), (7, "r2", [0]), (8, "lr", [0])]
val _ = reach "conditional assembly joins" [".if 1", "mov r0, #1", ".else", "mov r0, #2", ".endif",
  "mov r1, r0"] [(6, "r0", [2, 4])]
val _ = reach "cbz falls through and jumps"
  ["mov r0, #1", "cbz r1, .Lskip", "mov r0, #2", ".Lskip:", "mov r2, r0"]
  [(2, "r1", [0]), (5, "r0", [1, 3])]
val _ = reach_flags "adc reads the carry" ["adds r0, r0, #1", "adc r1, r1, #0"] [(2, "C", [1])]
val _ = reach "a register list with a range" ["mov r0, #0", "ldmia r0!, {r1-r3}", "add r4, r1, r3"]
  [(2, "r0", [1]), (3, "r1", [2]), (3, "r3", [2])]
val _ = reach "long multiplication"
  ["mov r0, #1", "mov r1, #2", "umull r2, r3, r0, r1", "add r4, r2, r3"]
  [(3, "r0", [1]), (3, "r1", [2]), (4, "r2", [3]), (4, "r3", [3])]
val _ = reach "movt keeps the low half" ["movw r0, #1", "movt r0, #2", "mov r1, r0"]
  [(2, "r0", [1]), (3, "r0", [2])]
val _ = reach "a shifted operand" ["mov r2, #1", "mov r1, #2", "add r0, r1, r2, lsl #2"]
  [(3, "r1", [2]), (3, "r2", [1])]
val _ = reach "a register shift" ["add r0, r1, r2, lsl r3"] [(1, "r1", [0]), (1, "r2", [0]), (1, "r3", [0])]
val _ = reach "a store reads everything" ["mov r0, #1", "mov r1, #2", "str r0, [r1, r2]"]
  [(3, "r0", [1]), (3, "r1", [2]), (3, "r2", [0])]
\<close>

subsection\<open>Diagnostics and unresolved jumps\<close>

ML\<open>
fun diag lines = ARM_Flow.diagnostics (flow_of lines)
fun starts_with p s = String.isPrefix p s

val _ =
  let val d = diag ["mov r3, #1", "mov r3, #2", "mov r0, r3", "bx lr"]
  in
    if length d = 1 andalso starts_with "dead definition: r3" (hd d) then writeln "OK: a dead definition"
    else fail ("FAILED: a dead definition: " ^ String.concatWith " | " d)
  end

val _ =
  let val d = diag ["add r0, r12, #1", "bx lr"]
  in
    if length d = 1 andalso starts_with "possibly uninitialised: r12" (hd d)
    then writeln "OK: an uninitialised use"
    else fail ("FAILED: an uninitialised use: " ^ String.concatWith " | " d)
  end

val _ =
  let val d = diag ["mov r0, #1", "mov r2, r0", "bx lr"]
  in
    if length d = 1 andalso starts_with "dead definition: r2" (hd d) then writeln "OK: a dead move"
    else fail ("FAILED: a dead move: " ^ String.concatWith " | " d)
  end

fun unres name lines n =
  let val got = length (ARM_Flow.unresolved (flow_of lines))
  in if got = n then writeln ("OK: " ^ name)
     else fail ("FAILED: " ^ name ^ ": expected " ^ Int.toString n ^ ", got " ^ Int.toString got)
  end

val _ = unres "bx to a register" ["bx r3"] 1
val _ = unres "a branch to an unknown symbol" ["b somewhere"] 1
val _ = unres "a branch to an offset" ["b .+4", "nop"] 0
val _ = unres "a return" ["bx lr"] 0
val _ = unres "a call and a return" ["mov r0, #0", "bl f", "bx lr"] 0
val _ = unres "a computed pc" ["add pc, pc, r0, lsl #2"] 1
val _ = unres "an indirect call is not a jump out" ["blx r3", "bx lr"] 0
\<close>

subsection\<open>The table and the markup\<close>

ML\<open>
val _ =
  let val missing = filter (fn (_, o1) => is_none (ARM_Flow.spec_of o1)) ARM_Isa.opcodes
  in
    if null missing then writeln ("OK: all " ^ Int.toString (length ARM_Isa.opcodes) ^ " opcodes have operand roles")
    else fail ("FAILED: no operand roles for " ^ String.concatWith " " (map #1 missing))
  end

fun count_in sub s =
  let fun go i n =
    case Substring.position sub (Substring.extract (s, i, NONE)) of
      (_, rest) => if Substring.isEmpty rest then n
                   else go (size s - Substring.size rest + size sub) (n + 1)
  in go 0 0 end

fun flow_reports lines =
  let
    val res = flow_of lines
    val collected = Unsynchronized.ref ([] : string list)
    val _ = Unsynchronized.setmp Private_Output.report_fn
              (fn outs => collected := String.concat outs :: !collected)
              (fn () => ARM_Flow.report res) ()
  in String.concat (!collected) end

fun markups name lines n =
  let val got = count_in "entity" (flow_reports lines)
  in if got = n then writeln ("OK: " ^ name)
     else fail ("FAILED: " ^ name ^ ": expected " ^ Int.toString n ^ " markups, got " ^ Int.toString got)
  end

(* a write is a reference to its reads, a read a reference to its writes *)
val _ = markups "markup of a straight line" ["mov r0, #1", "mov r1, #2", "add r2, r0, r1"] 4
val _ = markups "markup of a join" [".if 1", "mov r0, #1", ".else", "mov r0, #2", ".endif",
                                    "mov r1, r0"] 4
val _ = markups "no registers, no markup" ["nop", "b ."] 0

(* the theory option arm_flow *)
val _ =
  let
    val text = ["mov r0, #1", "mov r1, r0"]
    val source = Input.source false (String.concatWith "\n" text ^ "\n") (flow_pos, flow_pos)
    val root = the (ARM_Parse.parse_quiet ARM_Parse.Entry_File @{context} source)
    fun reports thy =
      let
        val collected = Unsynchronized.ref ([] : string list)
        val _ = Unsynchronized.setmp Private_Output.report_fn
                  (fn outs => collected := String.concat outs :: !collected)
                  (fn () => ARM_Flow.report_root thy root) ()
      in count_in "entity" (String.concat (!collected)) end
    val on = reports @{theory}
    val off = reports (Config.put_global ARM_Flow.arm_flow false @{theory})
  in
    if on = 2 andalso off = 0 then writeln "OK: the option arm_flow"
    else fail ("FAILED: the option arm_flow: " ^ Int.toString on ^ " markups on, "
               ^ Int.toString off ^ " off")
  end

val _ =
  let
    fun e off kind : ARM_Flow.ref_entry =
      {tgt_off = off, kind = kind, shown = "", dname = "", dpos = Position.none}
    val sorted = ARM_Flow.norm [e 30 "a", e 10 "b", e 30 "a", e 20 "c", e 10 "b"]
  in
    if map #tgt_off sorted = [10, 20, 30] then writeln "OK: the references are sorted and unique"
    else fail "FAILED: the references are not sorted and unique"
  end
\<close>

subsection\<open>The examples\<close>

ML\<open>
fun read_example name =
  File.read (Path.append (Resources.master_directory @{theory}) (Path.explode ("examples/" ^ name)))

val _ =
  List.app (fn name =>
    let
      val text = read_example name
      val source = Input.source false text (flow_pos, flow_pos)
      val root = the (ARM_Parse.parse_quiet ARM_Parse.Entry_File @{context} source)
      val res = the (ARM_Flow.analyse_root root)
      val n_uses = length (ARM_Flow.reaching res)
      val n_unres = length (ARM_Flow.unresolved res)
    in
      if n_uses > 0 then writeln ("OK: example " ^ name ^ ": " ^ Int.toString n_uses ^ " reads, "
                                  ^ Int.toString n_unres ^ " unresolved jump(s)")
      else fail ("FAILED: example " ^ name ^ " has no register reads")
    end) ["startup.s", "memcpy.s", "macros.s", "fpu.s", "context.s"]
\<close>

subsection\<open>A corpus\<close>

text\<open>
  As in \<^verbatim>\<open>ARM_Tests.thy\<close>, a directory of assembly files can be read by setting \<^verbatim>\<open>ARM_SRC\<close>. The output
  of a compiler is well formed: apart from the registers a function receives, no register is read
  before it is written. The reads that the analysis finds uninitialised (other than \<open>r12\<close> and the
  flags, which the compiler may use as it likes) are a measure of the quality of the table of the
  operands; they are summarised in \<^verbatim>\<open>$ARM_TEST_LOG.flow\<close>.
\<close>

ML\<open>
local
  fun asm_files p =
    if File.is_dir p
    then maps (fn n => asm_files (Path.append p (Path.basic n))) (sort_strings (File.read_dir p))
    else if String.isSuffix ".s" (Path.implode p) orelse String.isSuffix ".S" (Path.implode p)
    then [p] else []

  val root = getenv "ARM_SRC"
  val files = if root = "" orelse not (File.is_dir (Path.explode root)) then []
              else asm_files (Path.explode root)

  fun one path =
    let
      val name = Path.implode path
      val text = File.read path
      val source = Input.source true text (Position.file name, Position.none)
      fun run () =
        (case ARM_Parse.parse_quiet ARM_Parse.Entry_File @{context} source of
           NONE => (name ^ ": no result", 0, [])
         | SOME r =>
             let val res = the (ARM_Flow.analyse_root r)
             in (name, length (ARM_Flow.reaching res), ARM_Flow.diagnostics res) end)
    in
      (case Exn.capture run () of
         Exn.Res x => x
       | Exn.Exn e => (name ^ ": " ^ Runtime.exn_message e, ~1, []))
    end
in
  val corpus_results = Par_List.map one files
  val _ =
    if null files then ()
    else
      let
        val bad = filter (fn (_, n, _) => n < 0) corpus_results
        val uninit = maps (fn (f, _, ds) =>
                        map (fn d => f ^ ": " ^ d)
                          (filter (starts_with "possibly uninitialised") ds)) corpus_results
        val relevant = filter (fn d => not (String.isSubstring ": r12 " d) ) uninit
        val summary =
          "ARM_Flow_Tests: " ^ Int.toString (length files) ^ " file(s), "
          ^ Int.toString (length bad) ^ " failure(s), "
          ^ Int.toString (length uninit) ^ " possibly uninitialised read(s)\n"
          ^ String.concatWith "\n" (take 60 relevant)
        val _ = (case getenv "ARM_TEST_LOG" of
                   "" => () | f => File.write (Path.explode (f ^ ".flow")) (summary ^ "\n"))
      in (writeln (hd (String.fields (fn c => c = #"\n") summary)); List.app (fn (m, _, _) => fail m) bad) end
end
\<close>

ML\<open>val _ = report_failures ()\<close>

end

