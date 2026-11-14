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


theory ARM_Flow
  imports "ARM_AnaEval"
begin

section\<open>Register Define-Use Navigation\<close>

text\<open>
  \<^verbatim>\<open>Flow\<close> is a static analysis of the \<^emph>\<open>registers\<close> of an assembly unit: a reaching-definitions
  analysis on a control-flow graph that is built from the tree. Its result is a \<^emph>\<open>define-use
  navigation\<close> in the editor: on a register that is read, hovering lists the instructions that may
  have written the value (clicking jumps to the textually first one), and on a register that is
  written it lists the instructions that may read the value written. The flags are registers of
  their own: on a conditional instruction (\<open>bne\<close>, \<open>addeq\<close>) the mnemonic is linked to the instructions
  that may have set the flags the condition reads. The analysis is \<^emph>\<open>indicative\<close>: it
  over-approximates, and it rests on assumptions that are the usual ones of a code reader.

  \<^item> \<^bold>\<open>Operands.\<close> A table assigns to each of the 268 opcodes the role of each operand: written,
    read, or both (\<open>add r0, r1\<close> reads \<open>r0\<close>, \<open>movt\<close> and the multiply-accumulates read their
    destination), the lists of \<open>push\<close>, \<open>pop\<close>, \<open>ldm\<close>, \<open>vstm\<close> and so on, the base and index registers of
    a memory operand and the write-back of \<open>[r0, #4]!\<close> and \<open>[r0], #4\<close>. The single precision registers
    overlap the double precision ones (\<open>d0\<close> is \<open>s0\<close> and \<open>s1\<close>). The aliases of \<open>.req\<close> denote their
    register. The flags N, Z, C, V, the saturation flag Q, the SIMD flags GE and the floating point
    status \<open>fpscr\<close> are locations: set by the instructions that set them (\<open>cmp\<close>, \<open>tst\<close>, \<open>adds\<close>, \<open>vcmp\<close>,
    ...) and read by the conditions and by \<open>adc\<close>, \<open>sbc\<close>, \<open>rrx\<close>, \<open>sel\<close>.
  \<^item> \<^bold>\<open>Control flow.\<close> The graph has one node per instruction, in the order of the text. A branch
    goes to its target (a label, a numeric label \<open>1b\<close>/\<open>1f\<close>), a conditional branch and \<open>cbz\<close> also fall
    through, \<open>tbb\<close> and \<open>tbh\<close> go to the labels of the jump table that follows, and the code in the
    branches of \<open>.if\<close> and in \<open>.rept\<close> is a join and a loop. A conditional instruction defines its
    registers \<^emph>\<open>weakly\<close>: the earlier definitions remain. \<open>bx lr\<close>, \<open>pop {..., pc}\<close>, \<open>mov pc, lr\<close> return.
    \<open>bx r3\<close>, \<open>ldr pc, ...\<close>, \<open>add pc, ...\<close> and a branch to a symbol that is not in the unit are
    unresolved: they leave the graph, and are reported as such (see \<open>unresolved\<close>). A target like
    \<open>. + 4\<close> goes to the next instruction.
  \<^item> \<^bold>\<open>Entries and calls.\<close> The entries of the graph are the first instruction, the labels that
    \<open>.type\<close>, \<open>.thumb_func\<close> or a \<open>bl\<close> mark as functions, the labels whose address is taken
    (\<open>ldr r0, =f\<close>, \<open>.word f\<close>), and the instructions no branch leads to. At an entry the registers
    \<open>r0\<close>-\<open>r11\<close>, \<open>sp\<close>, \<open>lr\<close>, \<open>s0\<close>-\<open>s31\<close> and the system registers are \<^emph>\<open>assumed defined\<close> (arguments and
    callee-saved registers of the standard calling convention), while \<open>r12\<close> and the flags are not: a
    use that such a value may reach is \<^emph>\<open>possibly uninitialised\<close>. A \<open>bl\<close> reads \<open>r0\<close>-\<open>r3\<close> and
    \<open>s0\<close>-\<open>s15\<close> and redefines \<open>r0\<close>-\<open>r3\<close>, \<open>r12\<close>, \<open>lr\<close>, \<open>s0\<close>-\<open>s15\<close> and the flags; a return reads the
    results and the callee-saved registers. No memory is tracked: a value stored to the stack
    and loaded again is a new definition, and no code is assumed to modify itself.
  \<^item> \<^bold>\<open>Macros\<close> are not expanded: the register arguments of a macro call are read and (weakly)
    written; the bodies of the macros are not analysed.

  The result is reported as entity markup, as for the names (\<^verbatim>\<open>ARM_AnaEval.thy\<close>), several references per
  range, in the order of the text, so that the hyperlink of the editor is the textually first.
  The analysis runs after the binding pass in every \<open>arm\<close>, \<open>arm_stmt\<close> and \<open>arm_file\<close>, unless the
  theory option \<open>arm_flow\<close> is false; the option \<open>arm_flow_warnings\<close> additionally prints the uses that
  may be uninitialised and the definitions that no use reaches.
\<close>

ML\<open>
structure ARM_Flow = struct

structure A = ARM_Ast

type pos = Position.T

(* --- locations: the registers, the flags and the system registers -------------------------- *)

(* r0-r14 are 0-14, the single precision registers s0-s31 are 16-47 (the double precision
   registers d0-d15 are the pairs of them), d16-d31 are 48-63, the flags N Z C V Q GE are 64-69,
   fpscr is 70, the system registers are 80 on. The pc is not a location. *)
val loc_s0 = 16
val loc_d16 = 48
val loc_n = 64
val loc_z = 65
val loc_c = 66
val loc_v = 67
val loc_q = 68
val loc_ge = 69
val loc_fpscr = 70
val special_names = ["msp", "psp", "primask", "basepri", "faultmask", "control", "ipsr", "epsr"]

fun lc s = String.map Char.toLower s

fun core_num r = (case r of
    A.R0 => 0 | A.R1 => 1 | A.R2 => 2 | A.R3 => 3 | A.R4 => 4 | A.R5 => 5 | A.R6 => 6
  | A.R7 => 7 | A.R8 => 8 | A.R9 => 9 | A.R10 => 10 | A.R11 => 11 | A.R12 => 12 | A.SP => 13
  | A.LR => 14 | A.PC => 15)

val psr_all = [loc_n, loc_z, loc_c, loc_v, loc_q, loc_ge]

fun special_loc nm =
  (case find_index (fn x => x = nm) special_names of ~1 => [] | i => [80 + i])

fun locs_of_special s0 =
  let val s = lc s0
  in
    if member (op =) ["apsr", "xpsr", "iapsr", "eapsr", "iepsr", "mpsr", "apsr_nzcvqg"] s
    then psr_all
    else if s = "apsr_nzcvq" then [loc_n, loc_z, loc_c, loc_v, loc_q]
    else if s = "apsr_nzcv" then [loc_n, loc_z, loc_c, loc_v]
    else if s = "apsr_g" then [loc_ge]
    else if s = "fpscr" then [loc_fpscr]
    else if s = "basepri_max" then special_loc "basepri"
    else special_loc s
  end

fun locs_of_reg (r : A.reg) : int list = (case r of
    A.Core A.PC => []
  | A.Core c => [core_num c]
  | A.Single n => [loc_s0 + n]
  | A.Double n => if n < 16 then [loc_s0 + 2 * n, loc_s0 + 2 * n + 1] else [loc_d16 + n - 16]
  | A.Special s => locs_of_special s)

fun loc_name i =
  if i < 13 then "r" ^ Int.toString i
  else if i = 13 then "sp" else if i = 14 then "lr" else if i = 15 then "pc"
  else if i < 48 then "s" ^ Int.toString (i - loc_s0)
  else if i < 64 then "d" ^ Int.toString (i - loc_d16 + 16)
  else if i = loc_n then "N" else if i = loc_z then "Z" else if i = loc_c then "C"
  else if i = loc_v then "V" else if i = loc_q then "Q" else if i = loc_ge then "GE"
  else if i = loc_fpscr then "fpscr"
  else if i >= 80 andalso i - 80 < length special_names then List.nth (special_names, i - 80)
  else "?" ^ Int.toString i

fun is_flag i = i >= loc_n andalso i <= loc_fpscr

(* what is assumed to hold at an entry: the arguments, the callee-saved registers, the system
   registers; not r12, not the flags *)
fun assumed_at_entry i = not (i = 12 orelse (i >= loc_n andalso i <= loc_ge))

val tracked = List.tabulate (15, I) @ List.tabulate (55, fn i => 16 + i) @ List.tabulate (8, fn i => 80 + i)

(* what a return reads (the results, the callee-saved registers), what a jump out of the unit
   reads (everything that a callee may use), what a call reads and redefines *)
val ret_live = [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17] @ List.tabulate (16, fn i => 32 + i)
val exit_live = List.tabulate (12, I) @ [13, 14] @ List.tabulate (32, fn i => 16 + i)
val call_reads = [0, 1, 2, 3, 13] @ List.tabulate (16, fn i => 16 + i)
val call_writes = [0, 1, 2, 3, 12, 14] @ List.tabulate (16, fn i => 16 + i) @ [loc_n, loc_z, loc_c, loc_v]

(* --- occurrences ---------------------------------------------------------------------------- *)

(* One location, read or written by one place of the text: "name" is what is written there (a
   register, an alias, a mnemonic), "pos" where it starts. "shown": the place is a token that
   carries markup. "weak": a conditional write, which does not kill the earlier definitions.
   "aux": a write that no one is expected to read (a write-back, a flag, a clobber). *)
type occ = {loc : int, name : string, pos : pos, shown : bool, weak : bool, aux : bool,
            kind : string}

val k_def = "ARM register definition"
val k_call = "ARM register changed by a call"
val k_flag = "ARM flags definition"
val k_use = "ARM register use"
val k_entry = "ARM register value at entry"
val k_undef = "ARM register possibly uninitialised"

fun mk_occ kind loc name p shown weak aux : occ =
  {loc = loc, name = name, pos = p, shown = shown, weak = weak, aux = aux, kind = kind}

(* --- the roles of the operands -------------------------------------------------------------- *)

(* The operands of an opcode, one letter each, the shifts and alignments not counted: "d" is
   written, "u" read, "x" read and written, "-" neither, "m" a memory operand, "D" and "U" a
   register list that is written, read. The flag: for "add r0, #1" - one operand fewer than the
   letters: the first operand is also read. *)

(* The table *)
val families : (string * bool * A.opcode list) list = [
    ("duu", true,
     [A.ADC, A.ADD, A.ADDW, A.AND, A.ASR, A.BIC, A.EOR, A.LSL, A.LSR, A.ORN, A.ORR, A.ROR,
      A.RSB, A.SBC, A.SUB, A.SUBW, A.MUL, A.SDIV, A.UDIV]),
    ("du", false,
     [A.MOV, A.MVN, A.CLZ, A.RBIT, A.REV, A.REV16, A.REVSH, A.SXTB, A.SXTH, A.SXTB16, A.UXTB,
      A.UXTH, A.UXTB16, A.RRX, A.MRS, A.MSR, A.VMRS, A.VMSR, A.VABS, A.VNEG, A.VSQRT, A.VCVT,
      A.VCVTA, A.VCVTM, A.VCVTN, A.VCVTP, A.VCVTR, A.VRINTA, A.VRINTM, A.VRINTN, A.VRINTP,
      A.VRINTR, A.VRINTX, A.VRINTZ, A.VMOV]),
    ("xu", false,
     [A.VCVTB, A.VCVTT]),
    ("duu", false,
     [A.PKHBT, A.PKHTB, A.SXTAB, A.SXTAB16, A.SXTAH, A.UXTAB, A.UXTAB16, A.UXTAH, A.QADD,
      A.QADD16, A.QADD8, A.QASX, A.QDADD, A.QDSUB, A.QSAX, A.QSUB, A.QSUB16, A.QSUB8, A.SADD16,
      A.SADD8, A.SASX, A.SHADD16, A.SHADD8, A.SHASX, A.SHSAX, A.SHSUB16, A.SHSUB8, A.SMMUL,
      A.SMMULR, A.SMUAD, A.SMUADX, A.SMULBB, A.SMULBT, A.SMULTB, A.SMULTT, A.SMULWB, A.SMULWT,
      A.SMUSD, A.SMUSDX, A.SSAX, A.SSUB16, A.SSUB8, A.UADD16, A.UADD8, A.UASX, A.UHADD16,
      A.UHADD8, A.UHASX, A.UHSAX, A.UHSUB16, A.UHSUB8, A.UQADD16, A.UQADD8, A.UQASX, A.UQSAX,
      A.UQSUB16, A.UQSUB8, A.USAD8, A.USAX, A.USUB16, A.USUB8, A.SEL, A.VADD, A.VSUB, A.VMUL,
      A.VDIV, A.VNMUL, A.VMAXNM, A.VMINNM, A.VSEL]),
    ("xuu", false,
     [A.VMLA, A.VMLS, A.VNMLA, A.VNMLS, A.VFMA, A.VFMS, A.VFNMA, A.VFNMS]),
    ("duuu", false,
     [A.MLA, A.MLS, A.SMLABB, A.SMLABT, A.SMLATB, A.SMLATT, A.SMLAD, A.SMLADX, A.SMLAWB,
      A.SMLAWT, A.SMLSD, A.SMLSDX, A.SMMLA, A.SMMLAR, A.SMMLS, A.SMMLSR, A.USADA8]),
    ("dduu", false,
     [A.SMULL, A.UMULL]),
    ("xxuu", false,
     [A.SMLAL, A.SMLALBB, A.SMLALBT, A.SMLALTB, A.SMLALTT, A.SMLALD, A.SMLALDX, A.SMLSLD,
      A.SMLSLDX, A.UMAAL, A.UMLAL]),
    ("d-", false,
     [A.ADR, A.MOVW]),
    ("x-", false,
     [A.MOVT]),
    ("x--", false,
     [A.BFC]),
    ("xu--", false,
     [A.BFI]),
    ("du--", false,
     [A.SBFX, A.UBFX]),
    ("d-u", false,
     [A.SSAT, A.SSAT16, A.USAT, A.USAT16]),
    ("uu", false,
     [A.CMP, A.CMN, A.TST, A.TEQ, A.VCMP, A.VCMPE]),
    ("u-", false,
     [A.CBZ, A.CBNZ]),
    ("u", false,
     [A.BX, A.BLX]),
    ("dm", false,
     [A.LDR, A.LDRB, A.LDRBT, A.LDRH, A.LDRHT, A.LDRSB, A.LDRSBT, A.LDRSH, A.LDRSHT, A.LDRT,
      A.LDREX, A.LDREXB, A.LDREXH, A.VLDR]),
    ("ddm", false,
     [A.LDRD]),
    ("um", false,
     [A.STR, A.STRB, A.STRBT, A.STRH, A.STRHT, A.STRT, A.VSTR]),
    ("uum", false,
     [A.STRD]),
    ("dum", false,
     [A.STREX, A.STREXB, A.STREXH]),
    ("m", false,
     [A.TBB, A.TBH, A.PLD, A.PLDW, A.PLI]),
    ("uD", false,
     [A.LDM, A.LDMDB, A.LDMEA, A.LDMFD, A.LDMIA, A.VLDM, A.VLDMDB, A.VLDMIA]),
    ("uU", false,
     [A.STM, A.STMDB, A.STMEA, A.STMFD, A.STMIA, A.VSTM, A.VSTMDB, A.VSTMIA]),
    ("D", false,
     [A.POP, A.VPOP]),
    ("U", false,
     [A.PUSH, A.VPUSH]),
    ("--m", false,
     [A.LDC, A.LDC2, A.STC, A.STC2]),
    ("--u---", false,
     [A.MCR, A.MCR2]),
    ("--d---", false,
     [A.MRC, A.MRC2]),
    ("--uu-", false,
     [A.MCRR, A.MCRR2]),
    ("--dd-", false,
     [A.MRRC, A.MRRC2]),
    ("", false,
     [A.B, A.BL, A.BKPT, A.CDP, A.CDP2, A.CLREX, A.CPSID, A.CPSIE, A.DBG, A.DMB, A.DSB, A.ISB,
      A.IT, A.NOP, A.SEV, A.SVC, A.UDF, A.WFE, A.WFI, A.YIELD])]

fun spec_of (opc : A.opcode) : (string * bool) option =
  (case List.find (fn (_, _, ops) => member (op =) ops opc) families of
     SOME (letters, od, _) => SOME (letters, od)
   | NONE => NONE)

(* the flags *)
val arith_s = [A.ADC, A.ADD, A.RSB, A.SBC, A.SUB]
val logic_s = [A.AND, A.ASR, A.BIC, A.EOR, A.LSL, A.LSR, A.MOV, A.MVN, A.ORN, A.ORR, A.ROR, A.RRX]
val use_c = [A.ADC, A.SBC, A.RRX]
val def_q = [A.QADD, A.QSUB, A.QDADD, A.QDSUB, A.SSAT, A.SSAT16, A.USAT, A.USAT16, A.SMLABB,
             A.SMLABT, A.SMLATB, A.SMLATT, A.SMLAWB, A.SMLAWT, A.SMLAD, A.SMLADX, A.SMLSD, A.SMLSDX]
val def_ge = [A.SADD16, A.SADD8, A.SASX, A.SSAX, A.SSUB16, A.SSUB8, A.UADD16, A.UADD8, A.UASX,
              A.USAX, A.USUB16, A.USUB8]

fun cond_locs c = (case c of
    A.EQ => [loc_z] | A.NE => [loc_z] | A.CS => [loc_c] | A.CC => [loc_c] | A.MI => [loc_n]
  | A.PL => [loc_n] | A.VS => [loc_v] | A.VC => [loc_v] | A.HI => [loc_c, loc_z]
  | A.LS => [loc_c, loc_z] | A.GE => [loc_n, loc_v] | A.LT => [loc_n, loc_v]
  | A.GT => [loc_z, loc_n, loc_v] | A.LE => [loc_z, loc_n, loc_v] | A.AL => [])

fun cond_of_name s = (case lc s of
    "eq" => SOME A.EQ | "ne" => SOME A.NE | "cs" => SOME A.CS | "hs" => SOME A.CS
  | "cc" => SOME A.CC | "lo" => SOME A.CC | "mi" => SOME A.MI | "pl" => SOME A.PL
  | "vs" => SOME A.VS | "vc" => SOME A.VC | "hi" => SOME A.HI | "ls" => SOME A.LS
  | "ge" => SOME A.GE | "lt" => SOME A.LT | "gt" => SOME A.GT | "le" => SOME A.LE
  | "al" => SOME A.AL | _ => NONE)

(* --- registers in operands ------------------------------------------------------------------ *)

type alias = {locs : int list, pc : bool}

type rref = {locs : int list, name : string, pos : pos, pc : bool}

fun reg_of_op (al : alias Symtab.table) (o1 : pos A.operand) : rref option =
  let
    fun named s ni =
      (case Symtab.lookup al (lc s) of
         SOME {locs, pc} => SOME {locs = locs, name = s, pos = A.pos_of_NodeInfo ni, pc = pc}
       | NONE => NONE)
    fun plain r s ni =
      (case r of
         A.Special sp =>
           (case named s ni of
              SOME x => SOME x
            | NONE => SOME {locs = locs_of_special sp, name = s, pos = A.pos_of_NodeInfo ni,
                            pc = false})
       | _ => SOME {locs = locs_of_reg r, name = s, pos = A.pos_of_NodeInfo ni,
                    pc = (r = A.Core A.PC)})
  in
    (case o1 of
       A.OReg (r, s, _, ni) => plain r s ni
     | A.OScalar (r, s, _, ni) => plain r s ni
     | A.OExpr (A.ESym (A.Ident (s, _, ni))) =>
         (case named s ni of
            SOME x => SOME x
          | NONE =>
              if lc s = "apsr_nzcv"
              then SOME {locs = [loc_n, loc_z, loc_c, loc_v], name = s,
                         pos = A.pos_of_NodeInfo ni, pc = false}
              else NONE)
     | _ => NONE)
  end

fun opt NONE = [] | opt (SOME x) = [x]

(* "r4-r11" in a list: the registers from the first to the last *)
fun range_ref al a b ni : rref list =
  (case (reg_of_op al a, reg_of_op al b) of
     (SOME ra, SOME rb) =>
       (case (#locs ra, #locs rb) of
          (lo :: _, hi :: his) =>
            let val hi' = List.last (hi :: his)
            in [{locs = List.tabulate (Int.max (hi' - lo + 1, 1), fn i => lo + i),
                 name = #name ra ^ "-" ^ #name rb, pos = A.pos_of_NodeInfo ni, pc = false}] end
        | _ => [ra, rb])
   | (SOME ra, NONE) => [ra]
   | (NONE, SOME rb) => [rb]
   | (NONE, NONE) => [])

fun list_refs al os : rref list =
  maps (fn A.ORange (a, b, ni) => range_ref al a b ni | o1 => opt (reg_of_op al o1)) os

(* the registers of a memory operand: the base first, then the index (and its shifted form) *)
fun mem_refs al os : rref list =
  maps (fn A.OShift (_, _, SOME a, _) => opt (reg_of_op al a) | o1 => opt (reg_of_op al o1)) os

(* the registers of a shift that follows an operand: "r2, lsl r3" *)
fun shift_refs al ops : rref list =
  maps (fn A.OShift (_, _, SOME a, _) => opt (reg_of_op al a) | _ => []) ops

(* --- the targets of the branches ------------------------------------------------------------ *)

datatype tgt = TName of string | TLocal of string | TSelf | TUnknown

fun target_of_expr (e : pos A.expr) : tgt = (case e of
    A.ESym (A.Ident (s, _, _)) => TName s
  | A.ELocal (s, _) => TLocal s
  | A.EDot _ => TSelf
  | A.EParen (e1, _) => target_of_expr e1
  | A.EReloc (e1, _, _) => target_of_expr e1
  | A.EBinary (_, A.EDot _, _, _) => TUnknown
  | A.EBinary (_, a, b, _) =>
      (case target_of_expr a of TUnknown => target_of_expr b | t => t)
  | _ => TUnknown)

(* the symbols and the numeric labels an expression refers to *)
fun expr_targets (e : pos A.expr) : tgt list = (case e of
    A.ESym (A.Ident (s, _, _)) => [TName s]
  | A.ELocal (s, _) => [TLocal s]
  | A.EParen (e1, _) => expr_targets e1
  | A.EUnary (_, e1, _) => expr_targets e1
  | A.EReloc (e1, _, _) => expr_targets e1
  | A.EBinary (_, a, b, _) => expr_targets a @ expr_targets b
  | _ => [])

(* the symbol an address expression denotes: "f", "f + 1", not a difference of two labels *)
fun addr_syms (e : pos A.expr) : string list = (case e of
    A.ESym (A.Ident (s, _, _)) => [s]
  | A.EParen (e1, _) => addr_syms e1
  | A.EBinary (A.Add, a, A.ENum _, _) => addr_syms a
  | A.EBinary (A.Sub, a, A.ENum _, _) => addr_syms a
  | A.EBinary (A.Add, A.ENum _, b, _) => addr_syms b
  | _ => [])

fun operand_targets (o1 : pos A.operand) : tgt list = (case o1 of
    A.OExpr e => expr_targets e
  | _ => [])

(* --- the effects of an instruction ---------------------------------------------------------- *)

type effects =
  {uses : occ list, defs : occ list, falls : bool, tgts : tgt list, call : bool, ret : bool,
   indirect : bool, table : bool, callee : string option, taken : string list}

fun vmov_letters al (pops : pos A.operand list) =
  (case length pops of
     3 => (case pops of
             o1 :: _ => (case reg_of_op al o1 of
                           SOME {locs = l :: _, ...} => if l < 16 then "ddu" else "duu"
                         | _ => "duu")
           | [] => "duu")
   | 4 => "dduu"
   | _ => "du")

fun insn_effects (al : alias Symtab.table)
    (d : {text : string, opc : A.opcode, cond : A.cond option, setflags : bool,
          width : A.width option, dtypes : string list})
    (ops : pos A.operand list) (ni : pos A.nodeInfo) : effects =
  let
    val opc = #opc d
    val ipos = A.pos_of_NodeInfo ni
    val text = #text d
    val cond = #cond d
    val cond_br = (case cond of SOME c => c <> A.AL | NONE => false)
    val conditional = cond_br andalso not (member (op =) [A.B, A.VSEL] opc)
    val pops = filter (fn o1 => (case o1 of
                                   A.OShift _ => false | A.OAlign _ => false
                                 | A.OKeyword _ => false | _ => true)) ops
    val n = length pops
    val spec = spec_of opc
    val letters0 = (case opc of
                      A.VMOV => vmov_letters al pops
                    | _ => (case spec of SOME (s, _) => s | NONE => ""))
    val od = (case spec of SOME (_, b) => b | NONE => false)
    val letters = if od andalso n + 1 = size letters0 then "x" ^ String.extract (letters0, 2, NONE)
                  else letters0
    val deflt = if is_some spec then #"u" else #"x"
    val uses = Unsynchronized.ref ([] : occ list)
    val defs = Unsynchronized.ref ([] : occ list)
    val pc_written = Unsynchronized.ref false
    val base_sp = Unsynchronized.ref false
    val taken = Unsynchronized.ref ([] : string list)
    fun add_use (r : rref) =
      uses := rev (map (fn l => mk_occ k_use l (#name r) (#pos r) true false false) (#locs r)) @ !uses
    fun add_def aux (r : rref) =
      (if #pc r then pc_written := true else ();
       defs := rev (map (fn l => mk_occ k_def l (#name r) (#pos r) true conditional aux) (#locs r))
               @ !defs)
    fun add_both r = (add_use r; add_def false r)
    fun one (i, o1) =
      let
        val L = if i < size letters then String.sub (letters, i) else deflt
      in
        (case o1 of
           A.OMem (os, wb, _) =>
             let
               val regs = mem_refs al os
               val post = i + 1 < n andalso L = #"m"
             in
               app add_use regs;
               (case regs of
                  base :: _ =>
                    (if #locs base = [13] then base_sp := true else ();
                     if wb orelse post then add_def true base else ())
                | [] => ())
             end
         | A.OList (os, _, _) =>
             let val regs = list_refs al os
             in if L = #"D" then app (add_def false) regs else app add_use regs end
         | A.OLiteral (e, _) => taken := addr_syms e @ !taken
         | _ =>
             (case reg_of_op al o1 of
                NONE =>
                  (case (opc, o1) of
                     (A.ADR, A.OExpr e) => taken := addr_syms e @ !taken
                   | _ => ())
              | SOME r =>
                  let val wb = (case o1 of A.OReg (_, _, w, _) => w | _ => false)
                  in
                    (case L of
                       #"d" => add_def false r
                     | #"x" => add_both r
                     | #"u" => (add_use r; if wb then add_def true r else ())
                     | #"U" => add_use r
                     | #"D" => add_def false r
                     | #"m" => add_use r
                     | _ => ())
                  end))
      end
    val _ = app one (List.tabulate (n, fn i => (i, List.nth (pops, i))))
    val _ = app add_use (shift_refs al ops)
    (* the flags *)
    fun fl kind weak loc = mk_occ kind loc text ipos true (weak orelse conditional) true
    val it_cond =
      (case (opc, pops) of
         (A.IT, A.OExpr (A.ESym (A.Ident (s, _, _))) :: _) =>
           (case cond_of_name s of SOME c => cond_locs c | NONE => [])
       | _ => [])
    val flag_reads =
      (case cond of SOME c => cond_locs c | NONE => []) @ it_cond
      @ (if member (op =) use_c opc then [loc_c] else [])
      @ (if opc = A.SEL then [loc_ge] else [])
    val _ = uses := map (fn l => mk_occ k_use l text ipos true false true) flag_reads @ !uses
    val sf = #setflags d
    val nzcv = [loc_n, loc_z, loc_c, loc_v]
    val fdefs : (int * bool) list =
      (if member (op =) arith_s opc then (if sf then map (fn l => (l, false)) nzcv else [])
       else if member (op =) logic_s opc
       then (if sf then [(loc_n, false), (loc_z, false), (loc_c, true)] else [])
       else if opc = A.MUL then (if sf then [(loc_n, false), (loc_z, false)] else [])
       else if opc = A.CMP orelse opc = A.CMN then map (fn l => (l, false)) nzcv
       else if opc = A.TST orelse opc = A.TEQ
       then [(loc_n, false), (loc_z, false), (loc_c, true)]
       else if opc = A.VCMP orelse opc = A.VCMPE then [(loc_fpscr, false)]
       else [])
      @ (if member (op =) def_q opc then [(loc_q, true)] else [])
      @ (if member (op =) def_ge opc then [(loc_ge, false)] else [])
    val _ = defs := map (fn (l, w) => fl k_flag w l) fdefs @ !defs
    (* the stack pointer in push and pop *)
    val _ = if member (op =) [A.PUSH, A.POP, A.VPUSH, A.VPOP] opc
            then (uses := mk_occ k_use 13 text ipos false false true :: !uses;
                  defs := mk_occ k_def 13 text ipos false conditional true :: !defs)
            else ()
    (* calls *)
    val is_call = (opc = A.BL orelse opc = A.BLX)
    val _ = if is_call
            then (uses := map (fn l => mk_occ k_use l text ipos false false true) call_reads @ !uses;
                  defs := map (fn l => mk_occ k_call l text ipos true conditional true) call_writes
                          @ !defs)
            else ()
    val _ = if opc = A.SVC
            then (uses := map (fn l => mk_occ k_use l text ipos false false true) [0, 1, 2, 3]
                          @ !uses;
                  defs := mk_occ k_call 0 text ipos true true true :: !defs)
            else ()
    (* the control flow *)
    val first_reg = (case pops of o1 :: _ => reg_of_op al o1 | [] => NONE)
    val second_reg = (case pops of _ :: o2 :: _ => reg_of_op al o2 | _ => NONE)
    val is_lr = (fn SOME (r : rref) => #locs r = [14] | NONE => false)
    val first_tgt = (case pops of A.OExpr e :: _ => [target_of_expr e] | _ => [TUnknown])
    val callee = (case first_tgt of [TName s] => SOME s | _ => NONE)
    val pop_like = member (op =) [A.POP, A.LDM, A.LDMDB, A.LDMEA, A.LDMFD, A.LDMIA] opc
    val (falls, tgts, ret, indirect, table) =
      (case opc of
         A.B => (cond_br, first_tgt, false, false, false)
       | A.BL => (true, [], false, false, false)
       | A.BLX => (true, [], false, is_some first_reg, false)
       | A.BX => if is_lr first_reg then (cond_br, [], true, false, false)
                 else (cond_br, [], false, true, false)
       | A.CBZ => (true, (case pops of _ :: A.OExpr e :: _ => [target_of_expr e] | _ => [TUnknown]),
                   false, false, false)
       | A.CBNZ => (true, (case pops of _ :: A.OExpr e :: _ => [target_of_expr e] | _ => [TUnknown]),
                    false, false, false)
       | A.TBB => (false, [], false, false, true)
       | A.TBH => (false, [], false, false, true)
       | _ =>
           if !pc_written
           then
             (if pop_like orelse (opc = A.MOV andalso is_lr second_reg)
                 orelse (opc = A.LDR andalso !base_sp)
              then (conditional, [], true, false, false)
              else (conditional, [], false, true, false))
           else (true, [], false, false, false))
  in
    {uses = rev (!uses), defs = rev (!defs), falls = falls, tgts = tgts,
     call = is_call,
     ret = ret, indirect = indirect, table = table,
     callee = if is_call then callee else NONE,
     taken = filter (fn s => s <> "") (!taken)}
  end

(* --- the graph ------------------------------------------------------------------------------ *)

type node =
  {idx : int, pos : pos, text : string, uses : occ list, defs : occ list, post : occ list,
   falls : bool, tgts : tgt list, call : bool, ret : bool, indirect : bool,
   callee : string option}

type graph =
  {nodes : node vector, succ : int list vector, pred : int list vector, entries : int list,
   lpos : (string * pos) Inttab.table, unresolved : int list}

val data_directives = [".byte", ".hword", ".short", ".2byte", ".word", ".long", ".4byte", ".int"]
val section_directives =
  [".text", ".data", ".bss", ".section", ".pushsection", ".popsection", ".previous",
   ".subsection"]

fun stmt_directive (A.SDir (A.Ident (d, _, _), ops, _)) = SOME (lc d, ops)
  | stmt_directive _ = NONE

(* The targets of a jump table: the symbols and numeric labels the data directives that follow
   "tbb" refer to, but not the labels defined among them (the base of the table). *)
fun table_targets (rest : pos A.stmt list) : tgt list =
  let
    fun region (s :: ss) =
          (case s of
             A.SDir _ => s :: region ss
           | A.SLabel _ => s :: region ss
           | _ => [])
      | region [] = []
    val reg = region rest
    val own_names = map_filter (fn A.SLabel (A.LName id, _) => SOME (A.ident_name id) | _ => NONE) reg
    val own_nums = map_filter (fn A.SLabel (A.LNum (n, _), _) => SOME n | _ => NONE) reg
    val refs =
      maps (fn s =>
              (case stmt_directive s of
                 SOME (d, ops) => if member (op =) data_directives d then maps operand_targets ops else []
               | NONE => [])) reg
    fun own (TName s) = member (op =) own_names s
      | own (TLocal s) =
          member (op =) own_nums (String.substring (s, 0, size s - 1))
          andalso Char.toLower (String.sub (s, size s - 1)) = #"b"
      | own _ = false
  in filter (not o own) refs end

(* the sections that hold information about the program, not code or the data of the program *)
fun info_section nm0 =
  let val nm = String.translate (fn #"\"" => "" | c => String.str c) nm0
  in List.exists (fn p => String.isPrefix p nm) [".debug", ".eh_frame", ".ARM.", ".note", ".comment"] end

fun build (ss : pos A.stmt list) : graph =
  let
    val nodes = Unsynchronized.ref ([] : node list)
    val cnt = Unsynchronized.ref 0
    val pending = Unsynchronized.ref ([] : int list)
    val fedges = Unsynchronized.ref ([] : (int * int) list)
    val labels = Unsynchronized.ref ([] : (string * int) list)
    val locals = Unsynchronized.ref ([] : (string * int) list)
    val lab_wait = Unsynchronized.ref (NONE : (string * pos) option)
    val lpos = Unsynchronized.ref (Inttab.empty : (string * pos) Inttab.table)
    val funcs = Unsynchronized.ref ([] : string list)
    val thumb_func = Unsynchronized.ref false
    val in_table = Unsynchronized.ref false
    val skip_taken = Unsynchronized.ref false   (* in a section of debug information *)
    val al = Unsynchronized.ref (Symtab.empty : alias Symtab.table)

    fun new_node (mk : int -> node) =
      let
        val i = !cnt
        val nd = mk i
      in
        cnt := i + 1;
        nodes := nd :: !nodes;
        fedges := map (fn p => (p, i)) (!pending) @ !fedges;
        pending := (if #falls nd then [i] else []);
        (case !lab_wait of
           SOME lp => (lpos := Inttab.update (i, lp) (!lpos); lab_wait := NONE)
         | NONE => ());
        i
      end

    fun note_label name p =
      (if is_none (!lab_wait) then lab_wait := SOME (name, p) else ())

    fun make_node text ipos (e : effects) extra_tgts =
      let
        val i = new_node (fn i =>
          {idx = i, pos = ipos, text = text, uses = #uses e, defs = #defs e, post = [], falls = #falls e,
           tgts = #tgts e @ extra_tgts, call = #call e, ret = #ret e, indirect = #indirect e,
           callee = #callee e})
      in
        app (fn s => funcs := s :: !funcs) (#taken e);
        (case #callee e of SOME s => funcs := s :: !funcs | NONE => ());
        in_table := #table e;
        i
      end

    fun go [] = ()
      | go (s :: rest) = (step s rest; go rest)

    and step s rest =
      (case s of
         A.SLabel (A.LName (A.Ident (name, _, ni)), _) =>
           (labels := (name, !cnt) :: !labels;
            note_label name (A.pos_of_NodeInfo ni);
            if !thumb_func then (funcs := name :: !funcs; thumb_func := false) else ())
       | A.SLabel (A.LNum (num, ni), _) =>
           (locals := (num, !cnt) :: !locals; note_label num (A.pos_of_NodeInfo ni))
       | A.SInsn (A.Insn (d, ops, ni)) =>
           let
             val e = insn_effects (!al) d ops ni
             val extra = if #table e then table_targets rest else []
           in ignore (make_node (#text d) (A.pos_of_NodeInfo ni) e extra) end
       | A.SCall (A.Ident (name, _, _), ops, ni) =>
           (* a macro call: its register arguments are read and written *)
           let
             val regs = maps (fn o1 => opt (reg_of_op (!al) o1)) ops
             val p = A.pos_of_NodeInfo ni
             val uses = maps (fn (r : rref) =>
                                map (fn l => mk_occ k_use l (#name r) (#pos r) true false false)
                                  (#locs r)) regs
             val defs = maps (fn (r : rref) =>
                                map (fn l => mk_occ k_def l (#name r) (#pos r) true true true)
                                  (#locs r)) regs
             val e = {uses = uses, defs = defs, falls = true, tgts = [], call = false, ret = false,
                      indirect = false, table = false, callee = NONE, taken = []} : effects
           in ignore (make_node name p e []) end
       | A.SDir (A.Ident (d, _, _), ops, _) =>
           let val ld = lc d
           in
             if ld = ".thumb_func" then thumb_func := true
             else if ld = ".type"
             then (case ops of
                     A.OExpr (A.ESym (A.Ident (nm, _, _))) :: A.OPercent (A.Ident (k, _, _), _) :: _ =>
                       if String.isSuffix "function" (lc k) then funcs := nm :: !funcs else ()
                   | _ => ())
             else if ld = ".unreq"
             then (case ops of
                     A.OExpr (A.ESym (A.Ident (nm, _, _))) :: _ =>
                       al := Symtab.delete_safe (lc nm) (!al)
                   | _ => ())
             else if member (op =) section_directives ld
             then (pending := [];
                   skip_taken :=
                     (ld = ".section" andalso
                      (case ops of
                         A.OExpr (A.ESym (A.Ident (nm, _, _))) :: _ => info_section nm
                       | A.OExpr (A.EString (nm, _)) :: _ => info_section nm
                       | _ => false)))
             else if member (op =) [".word", ".long", ".4byte", ".int"] ld
                     andalso not (!in_table) andalso not (!skip_taken)
             then funcs := maps (fn A.OExpr e => addr_syms e | _ => []) ops @ !funcs
             else ()
           end
       | A.SReq (A.Ident (nm, _, _), o1, _) =>
           (case reg_of_op (!al) o1 of
              SOME r => al := Symtab.update (lc nm, {locs = #locs r, pc = #pc r}) (!al)
            | NONE => ())
       | A.SCond (brs, els, _) =>
           let
             val p0 = !pending
             val exits = Unsynchronized.ref ([] : int list)
             fun branch body = (pending := p0; go body; exits := !pending @ !exits)
             val _ = app (fn A.Branch (_, _, body, _) => branch body) brs
           in
             (case els of
                SOME b => (branch b; pending := distinct (op =) (!exits))
              | NONE => pending := distinct (op =) (p0 @ !exits))
           end
       | A.SRep (_, _, body, _) =>
           let
             val p0 = !pending
             val first = !cnt
           in
             go body;
             if !cnt > first then fedges := map (fn p => (p, first)) (!pending) @ !fedges else ();
             pending := distinct (op =) (!pending @ p0)
           end
       | A.SAssign _ => ()
       | A.SMacro _ => ()
       | A.SExitm _ => ())

    val _ = go ss
    val nds = Vector.fromList (rev (!nodes))
    val n = Vector.length nds
    val label_tab =
      fold (fn (nm, i) => fn t => Symtab.update (nm, i) t) (!labels) Symtab.empty
    fun ok i = i < n
    fun resolve_local i text =
      let
        val len = size text
        val num = String.substring (text, 0, len - 1)
        val backward = (Char.toLower (String.sub (text, len - 1)) = #"b")
        val defs = filter (fn (m, _) => m = num) (!locals)   (* the latest first *)
      in
        if backward then
          (case List.find (fn (_, j) => j <= i) defs of SOME (_, j) => SOME j | NONE => NONE)
        else
          (case List.filter (fn (_, j) => j > i andalso ok j) (rev defs) of
             (_, j) :: _ => SOME j | [] => NONE)
      end
    fun resolve i t = (case t of
        TName nm => (case Symtab.lookup label_tab nm of SOME j => if ok j then SOME j else NONE | NONE => NONE)
      | TLocal s => resolve_local i s
      | TSelf => SOME i
      | TUnknown => NONE)
    (* per node: its successors, and whether it jumps out of the unit *)
    val jumps =
      Vector.map (fn (nd : node) =>
        let
          val i = #idx nd
          val rs = map (fn t => (t, resolve i t)) (#tgts nd)
          val targets = map_filter #2 rs
          val unknown_next = if List.exists (fn (t, r) => t = TUnknown) rs andalso ok (i + 1)
                             then [i + 1] else []
          val unresolved =
            List.exists (fn (t, r) => is_none r andalso t <> TUnknown) rs
            orelse (#indirect nd andalso not (#call nd))
        in (targets @ unknown_next, unresolved) end) nds
    val jump_edges = List.concat (map (fn (nd : node) =>
                       map (fn j => (#idx nd, j)) (#1 (Vector.sub (jumps, #idx nd)))) (Vector.foldr (op ::) [] nds))
    val edges = distinct (op =) (!fedges @ jump_edges)
    val succ_a = Array.array (n, [] : int list)
    val pred_a = Array.array (n, [] : int list)
    val _ = app (fn (a, b) =>
              (Array.update (succ_a, a, b :: Array.sub (succ_a, a));
               Array.update (pred_a, b, a :: Array.sub (pred_a, b)))) edges
    val succ = Vector.tabulate (n, fn i => sort int_ord (Array.sub (succ_a, i)))
    val pred = Vector.tabulate (n, fn i => sort int_ord (Array.sub (pred_a, i)))
    (* the implicit reads of a return and of a jump out of the unit: after the instruction has
       written what it writes (a "pop {r4, pc}" returns the r4 it has loaded) *)
    val nodes' = Vector.map (fn (nd : node) =>
      let
        val extra =
          if #ret nd then ret_live
          else if #2 (Vector.sub (jumps, #idx nd)) then exit_live
          else []
      in
        if null extra then nd
        else
          {idx = #idx nd, pos = #pos nd, text = #text nd, uses = #uses nd, defs = #defs nd,
           post = map (fn l => mk_occ k_use l (#text nd) (#pos nd) false false true) extra,
           falls = #falls nd, tgts = #tgts nd, call = #call nd, ret = #ret nd,
           indirect = #indirect nd, callee = #callee nd}
      end) nds
    (* the entries *)
    val named_entries = map_filter (fn nm => Symtab.lookup label_tab nm) (!funcs)
    val entries =
      sort_distinct int_ord
        ((if n > 0 then [0] else [])
         @ filter ok named_entries
         @ filter (fn i => null (Vector.sub (pred, i))) (List.tabulate (n, I)))
    val unresolved = filter (fn i => #2 (Vector.sub (jumps, i))) (List.tabulate (n, I))
  in
    {nodes = nodes', succ = succ, pred = pred, entries = entries, lpos = !lpos,
     unresolved = unresolved}
  end

(* --- reaching definitions ------------------------------------------------------------------- *)

(* A definition site is the number of the instruction times 128, plus the location; the value at
   an entry is a negative site: -(2e+1) for what is assumed defined, -(2e+2) for what is not. *)
type state = int list Inttab.table

fun site_of (nd : int) loc = nd * 128 + loc

val union_sites = Ord_List.union int_ord

fun join_state (a : state, b : state) : state =
  Inttab.join (fn _ => fn (x, y) => union_sites x y) (a, b)

fun state_size (st : state) = Inttab.fold (fn (_, l) => fn n => n + length l) st 0

fun entry_state e : state =
  fold (fn loc => Inttab.update (loc, [if assumed_at_entry loc then ~(2 * e + 1) else ~(2 * e + 2)]))
    tracked Inttab.empty

fun write_node (nd : node) (st : state) : state =
  fold (fn (d : occ) => fn st =>
          let
            val site = site_of (#idx nd) (#loc d)
            val old = the_default [] (Inttab.lookup st (#loc d))
          in Inttab.update (#loc d, if #weak d then union_sites old [site] else [site]) st end)
    (#defs nd) st

type use_rec = {node : int, occ : occ, sites : int list}

type result =
  {graph : graph, uses : use_rec list, used : unit Inttab.table, visited : unit Inttab.table}

fun analyse (ss : pos A.stmt list) : result =
  let
    val g = build ss
    val nodes = #nodes g
    val n = Vector.length nodes
    val succ = #succ g
    val pred = #pred g
    val entry_set = Inttab.make (map (fn e => (e, ())) (#entries g))
    fun is_entry i = Inttab.defined entry_set i
    (* the blocks: a node begins one if the flow does not simply arrive from its predecessor *)
    fun leader i =
      i = 0 orelse is_entry i orelse Vector.sub (pred, i) <> [i - 1]
      orelse Vector.sub (succ, i - 1) <> [i]
    val firsts = filter leader (List.tabulate (n, I))
    val nb = length firsts
    val first_a = Vector.fromList firsts
    val last_a = Vector.tabulate (nb, fn b =>
                   if b + 1 < nb then Vector.sub (first_a, b + 1) - 1 else n - 1)
    val block_of = Array.array (n, 0)
    val _ = Vector.appi (fn (b, f) =>
              List.app (fn i => Array.update (block_of, i, b))
                (List.tabulate (Vector.sub (last_a, b) - f + 1, fn k => f + k))) first_a
    val ins = Array.array (nb, NONE : state option)
    val queued = Array.array (nb, false)
    val queue = Unsynchronized.ref ([] : int list)
    fun push b = if Array.sub (queued, b) then () else (Array.update (queued, b, true); queue := b :: !queue)
    fun run_block b st =
      let
        fun loop i st = if i > Vector.sub (last_a, b) then st else loop (i + 1) (write_node (Vector.sub (nodes, i)) st)
      in loop (Vector.sub (first_a, b)) st end
    fun merge_into b st =
      let
        val old = Array.sub (ins, b)
        val new = (case old of NONE => st | SOME o1 => join_state (o1, st))
        val changed = (case old of NONE => true | SOME o1 => state_size new > state_size o1)
      in if changed then (Array.update (ins, b, SOME new); push b) else () end
    val _ = app (fn e => merge_into (Array.sub (block_of, e)) (entry_state e)) (#entries g)
    fun drain () =
      (case !queue of
         [] => ()
       | _ =>
           let
             val work = rev (!queue)
             val _ = queue := []
             val _ = app (fn b => Array.update (queued, b, false)) work
             val _ = app (fn b =>
                       (case Array.sub (ins, b) of
                          NONE => ()
                        | SOME st =>
                            let
                              val out = run_block b st
                              val last = Vector.sub (last_a, b)
                            in
                              app (fn s => merge_into (Array.sub (block_of, s)) out)
                                (Vector.sub (succ, last))
                            end)) work
           in drain () end)
    val _ = drain ()
    (* the reaching sites of every use *)
    val used = Unsynchronized.ref (Inttab.empty : unit Inttab.table)
    val visited = Unsynchronized.ref (Inttab.empty : unit Inttab.table)
    val uses = Unsynchronized.ref ([] : use_rec list)
    fun replay b st =
      let
        fun loop i st =
          if i > Vector.sub (last_a, b) then ()
          else
            let
              val nd = Vector.sub (nodes, i)
              val _ = visited := Inttab.update (i, ()) (!visited)
              fun reads st' =
                app (fn (u : occ) =>
                       let val sites = the_default [] (Inttab.lookup st' (#loc u))
                       in
                         uses := {node = i, occ = u, sites = sites} :: !uses;
                         used := fold (fn s => Inttab.update (s, ())) sites (!used)
                       end)
              val _ = reads st (#uses nd)
              val st1 = write_node nd st
              val _ = reads st1 (#post nd)
            in loop (i + 1) st1 end
      in loop (Vector.sub (first_a, b)) st end
    val _ = Vector.appi (fn (b, _) =>
              (case Array.sub (ins, b) of NONE => () | SOME st => replay b st)) first_a
  in
    {graph = g, uses = rev (!uses), used = !used, visited = !visited}
  end

(* --- the result as markup ------------------------------------------------------------------- *)

fun line_sfx p = (case Position.line_of p of SOME l => " (line " ^ Int.toString l ^ ")" | NONE => "")

fun off_of p = the_default 0 (Position.offset_of p)

(* the occurrence that a definition site stands for *)
fun site_occ (res : result) s : occ option =
  if s < 0 then NONE
  else
    let
      val nd = Vector.sub (#nodes (#graph res), s div 128)
      val loc = s mod 128
    in List.find (fn (d : occ) => #loc d = loc) (rev (#defs nd)) end

(* what a site is, for a reference to it: the name written there, where, and what kind *)
fun site_target (res : result) s : string * pos * string =
  let
    val g = #graph res
    val nodes = #nodes g
  in
    if s >= 0 then
      let val nd = Vector.sub (nodes, s div 128)
      in (case site_occ res s of
            SOME d => (#name d, #pos d, #kind d)
          | NONE => (#text nd, #pos nd, k_def))
      end
    else
      let
        val e = (~s - 1) div 2
        val nd = Vector.sub (nodes, e)
        val (nm, p) = (case Inttab.lookup (#lpos g) e of SOME x => x | NONE => (#text nd, #pos nd))
      in (nm, p, if (~s) mod 2 = 1 then k_entry else k_undef) end
  end

type ref_entry = {tgt_off : int, kind : string, shown : string, dname : string, dpos : pos}

type refs = string * pos * ref_entry list * ref_entry list

fun collect (res : result) : refs Inttab.table =
  let
    fun add_up k name p e tab =
      Inttab.map_default (k, (name, p, [], [])) (fn (nm, ps, u, d) => (nm, ps, e :: u, d)) tab
    fun add_down k name p e tab =
      Inttab.map_default (k, (name, p, [], [])) (fn (nm, ps, u, d) => (nm, ps, u, e :: d)) tab
    fun one (u : use_rec) tab =
      let
        val occ = #occ u
        val upos = #pos occ
        val tab1 =
          if #shown occ andalso is_some (Position.offset_of upos)
          then
            fold (fn s => fn t =>
                    let val (dn, dp, kind) = site_target res s
                    in
                      if is_some (Position.offset_of dp)
                      then add_up (off_of upos) (#name occ) upos
                             {tgt_off = off_of dp, kind = kind,
                              shown = loc_name (#loc occ) ^ line_sfx dp, dname = dn, dpos = dp} t
                      else t
                    end) (#sites u) tab
          else tab
      in
        fold (fn s => fn t =>
                (case site_occ res s of
                   SOME d =>
                     if #shown d andalso is_some (Position.offset_of (#pos d))
                        andalso is_some (Position.offset_of upos)
                     then add_down (off_of (#pos d)) (#name d) (#pos d)
                            {tgt_off = off_of upos, kind = k_use,
                             shown = loc_name (#loc occ) ^ line_sfx upos, dname = #name occ,
                             dpos = upos} t
                     else t
                 | NONE => t)) (#sites u) tab1
      end
  in fold one (#uses res) Inttab.empty end

fun norm (es : ref_entry list) : ref_entry list =
  let
    val sorted = sort (fn (a, b) =>
                   (case Int.compare (#tgt_off a, #tgt_off b) of
                      EQUAL => String.compare (#kind a, #kind b)
                    | x => x)) es
    fun dedupe (a :: b :: rest) =
          if #tgt_off a = #tgt_off b andalso #kind a = #kind b then dedupe (a :: rest)
          else a :: dedupe (b :: rest)
      | dedupe l = l
  in dedupe sorted end

fun report_ref (use_name, use_pos) (e : ref_entry) =
  Position.report (AnaEval.name_range (use_name, use_pos))
    (Position.entity_markup (#kind e)
       (#shown e, AnaEval.name_range (#dname e, #dpos e)))

(* The references of a range, the definitions of a read first (the hyperlink is the first
   reported), then the reads of a write; each in the order of the text. *)
fun report (res : result) : unit =
  Inttab.fold (fn (_, (name, p, ups, downs)) => fn () =>
                 (app (report_ref (name, p)) (norm ups); app (report_ref (name, p)) (norm downs)))
    (collect res) ()

(* --- diagnostics ---------------------------------------------------------------------------- *)

fun undefined_site s = s < 0 andalso (~s) mod 2 = 0

(* the uses that may read a value that no one has written, and the definitions that no use reads,
   in the order of the text *)
fun diagnostics (res : result) : string list =
  let
    val uninit =
      map_filter (fn (u : use_rec) =>
                    let val occ = #occ u
                    in
                      if #shown occ andalso List.exists undefined_site (#sites u)
                      then SOME (off_of (#pos occ),
                                 "possibly uninitialised: " ^ loc_name (#loc occ) ^ " in "
                                 ^ #name occ ^ Position.here (#pos occ))
                      else NONE
                    end) (#uses res)
    val nodes = #nodes (#graph res)
    val dead =
      maps (fn (nd : node) =>
              if not (Inttab.defined (#visited res) (#idx nd)) then []
              else
                map_filter (fn (d : occ) =>
                              if #shown d andalso not (#aux d) andalso not (is_flag (#loc d))
                                 andalso #loc d <> 13
                                 andalso not (Inttab.defined (#used res) (site_of (#idx nd) (#loc d)))
                              then SOME (off_of (#pos d),
                                         "dead definition: " ^ #name d ^ " is not read"
                                         ^ Position.here (#pos d))
                              else NONE) (#defs nd))
        (Vector.foldr (op ::) [] nodes)
  in map #2 (sort (fn (a, b) => Int.compare (#1 a, #1 b)) (uninit @ dead)) end

(* the instructions that jump out of the unit to a place that is not known *)
fun unresolved (res : result) : pos list =
  map (fn i => #pos (Vector.sub (#nodes (#graph res), i))) (#unresolved (#graph res))

(* --- for the tests and the manual ----------------------------------------------------------- *)

fun site_line (res : result) s =
  if s < 0 then (if (~s) mod 2 = 1 then 0 else ~1)
  else let val (_, p, _) = site_target res s in the_default 0 (Position.line_of p) end

(* per read of a register (or, with "flags", of a flag): its line, the register, and the lines of
   the instructions that may have written the value (0: the value at an entry; -1: no one) *)
fun reaching_gen flags (res : result) : (int * string * int list) list =
  map_filter (fn (u : use_rec) =>
                let val occ = #occ u
                in
                  if #shown occ andalso is_flag (#loc occ) = flags
                     andalso (flags orelse not (#aux occ))
                  then SOME (the_default 0 (Position.line_of (#pos occ)), loc_name (#loc occ),
                             sort_distinct int_ord (map (site_line res) (#sites u)))
                  else NONE
                end) (#uses res)

val reaching = reaching_gen false
val reaching_flags = reaching_gen true

(* per write of a register: its line, the register, and the lines of the instructions that may
   read the value *)
fun readers (res : result) : (int * string * int list) list =
  let
    val tab =
      fold (fn (u : use_rec) => fn t =>
              fold (fn s => fn t' =>
                      if s >= 0
                      then Inttab.map_default (s, []) (cons (the_default 0 (Position.line_of (#pos (#occ u))))) t'
                      else t') (#sites u) t) (#uses res) Inttab.empty
    val nodes = #nodes (#graph res)
  in
    maps (fn (nd : node) =>
            map_filter (fn (d : occ) =>
                          if #shown d andalso not (#aux d)
                          then SOME (the_default 0 (Position.line_of (#pos d)), loc_name (#loc d),
                                     sort_distinct int_ord
                                       (the_default [] (Inttab.lookup tab (site_of (#idx nd) (#loc d)))))
                          else NONE) (#defs nd))
      (Vector.foldr (op ::) [] nodes)
  end

(* --- the commands ---------------------------------------------------------------------------- *)

val arm_flow = Attrib.setup_config_bool \<^binding>\<open>arm_flow\<close> (K true)
val arm_flow_warnings = Attrib.setup_config_bool \<^binding>\<open>arm_flow_warnings\<close> (K false)

fun analyse_root (root : pos A.root) : result option = (case root of
    A.Source (A.File (ss, _)) => SOME (analyse ss)
  | A.Stmts ss => SOME (analyse ss)
  | A.Stmt s => SOME (analyse [s])
  | _ => NONE)

fun report_root thy (root : pos A.root) : unit =
  if not (Config.get_global thy arm_flow) then ()
  else
    (case analyse_root root of
       NONE => ()
     | SOME res =>
         (report res;
          if Config.get_global thy arm_flow_warnings then app warning (diagnostics res) else ()))

end
\<close>

end
