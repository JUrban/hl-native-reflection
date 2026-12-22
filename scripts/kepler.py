#!/usr/bin/env python3
"""Port proof scripts after nonlinear/merge_ineq.hl. Preserve the statements."""
from pathlib import Path
import re
import subprocess as sp

build = Path(__file__).resolve().parents[1] / "build"
src = build / "flyspeck"
pin = "1ce0353008eba83d3c76ae9a25c3c242e4802d53"
out = build / "kepler"
out.mkdir(exist_ok=True)
ports = []


def read(name):
    rel = name[3:] if name.startswith("../") else "text_formalization/" + name
    return sp.check_output(
        ["git", "show", f"{pin}:{rel}"], cwd=src
    ).decode("latin-1").replace("\r\n", "\n")


def write(name, text):
    ports.append(name)
    p = out / name.removeprefix("../")
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(text.encode("latin-1"))


# The old proof selects assumptions by position after WF_INDUCT_TAC.
# Prove the same result directly by induction on the finite set W.
name = "local/WRGCVDR.hl"
s = read(name)
i = s.index("let EXISTS_SMALLEST_ELMS = prove_by_refinement")
a = s.index("[WF_INDUCT_TAC", i)
b = s.index(";;", a)
s = s[:i] + s[i:a].replace("prove_by_refinement", "prove") + r"""
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`W:A->bool`,`W:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:A`;`s:A->bool`] THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; IN_INSERT] THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM (MP_TAC o MATCH_MP (TAUT `(a ==> b ==> c ==> d) ==> a /\ b /\ c ==> d`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `(ll:A->A->bool) x v` THENL
     [EXISTS_TAC `x:A`; EXISTS_TAC `v:A`] THEN ASM_MESON_TAC[]])""" + s[b:]
write(name, s)

# The final equality can be oriented in either direction by EQ_SYM_EQ.
name = "local/local_lemmas.hl"
s = read(name)
i = s.index("let LOOP_SET_DETER_FIRTS_ELMS")
a = s.index("ASM_SIMP_TAC[GSYM SUBSET_CARD_EQ]", i)
assert a < s.index(";;", i)
s = s[:a] + s[a:].replace("ASM_SIMP_TAC[GSYM SUBSET_CARD_EQ]",
                          "ASM_MESON_TAC[CARD_SUBSET_EQ]", 1)
# ASM_SIMP_TAC now solves the azimuth goal. The next two tactics
# would be applied to the other conjunct.
i = s.index("let KCHMAMG")
a = s.index("UNDISCH_TAC `!x n.\n", i)
b = s.index("SUBGOAL_THEN` &0 < sin", a)
assert s[a:b].endswith("MESON_TAC[];\n")
s = s[:a] + s[b:]
write(name, s)

# Have ocamlc handle the 19,715-entry literal with a larger stack, as in
# the standalone archive comparison. There are no proofs in this object.
write("../formal_graph/archive/archive_all.ml",
      '#directory "../tame";;\n#load "archive_data.cmo";;\n'
      'module Archive_all = Archive_data.Archive_all;;\n')


# Collect disjoint wall times for the two operations called at almost
# every LP leaf. The total step includes get_ineqs, so subtract that at
# reporting time. Do not change any intermediate theorem.
name = "../formal_lp/hypermap/main/prove_flyspeck_lp.hl"
s = read(name)
i = s.index("let get_ineqs (hyp_list_tm")
s = s[:i] + """
let nc_row_s = ref 0. and nc_step_s = ref 0. and nc_leaves = ref 0;;
let nc_lp_time r f =
  let start = Unix.gettimeofday() in
  let result = f() in
  r := !r +. (Unix.gettimeofday() -. start);
  result;;

""" + s[i:]
a = s.index("let precision_constant", s.index("let prove_flyspeck_lp_step1"))
b = s.index(";;", a)
s = (s[:a] + "incr nc_leaves; nc_lp_time nc_step_s (fun () ->\n  "
     "let get_ineqs data flag prec name ids =\n"
     "    nc_lp_time nc_row_s (fun () -> get_ineqs data flag prec name ids) in\n  "
     + s[a:b] + ")" + s[b:])
# Try a balanced sum of sparse rows using exactly the same HOL
# addition rule. A zero-length sum still needs the dummy theorem.
helper = """
let nc_balanced = ref false and nc_sum_s = ref 0.;;
let nc_sum_rows left rows =
  nc_lp_time nc_sum_s (fun () ->
    if not !nc_balanced then
      if left then List.fold_left add_step' dummy rows
      else List.fold_right add_step' rows dummy
    else
      let first th =
        try (rand o lhand o rand o lhand o concl) th
        with Failure _ -> a_var_real in
      let rec pair = function
        | x::y::more -> add_step' x y :: pair more
        | rest -> rest in
      let rec combine = function
        | [] -> dummy
        | [x] -> x
        | xs -> combine (pair xs) in
      combine (if left then
        List.sort (fun a b -> Stdlib.compare (first a) (first b)) rows
        else rows));;

"""
i = s.index("let get_ineqs (hyp_list_tm")
s = s[:i] + helper + s[i:]
for old, new in [("List.fold_left add_step' dummy s1", "nc_sum_rows true s1"),
                 ("List.fold_right add_step' ineqs2 dummy", "nc_sum_rows false ineqs2")]:
    assert s.index(old) < s.index(";;", s.index("let prove_flyspeck_lp_step1"))
    s = s.replace(old, new, 1)
# The verifier consumes only the resulting graph term. Construct the
# very same base-200 vertices directly as good_list_archive does.
i = s.index("let verify_lp_certificate certificate good_th")
a = s.index("let hyp_list0_tm = (to_num o create_hol_list) hyp_list in", i)
s = ('needs "../../proof/kepler_lists.ml";;\n' +
     s[:a] + s[a:].replace("(to_num o create_hol_list) hyp_list",
                           "nc_lp_graph_term hyp_list", 1))
write(name, s)

# Feed all checked results into the unchanged proof of ALL and its corollary.
name = "tame/linear_programming_results.hl"
s = read(name)
call = "Verify_all.verify_all test_archive_ids (Some good_list_archive_table)"
assert s.count(call) == 1
write(name, 'needs "../../proof/kepler_lp.ml";;\n' +
      s.replace(call, "nc_lp_verify ()"))

# The bootstrap's arithmetic 'order' is already a HOL constant. Rename
# the local-fan operation uniformly in HOL quotations, leaving OCaml
# names and both copies of the defining equation in sync.
for unit in ("NKEZBFC", "localization", "MTUWLUN", "XWITCCN", "QKNVMLB"):
    name = f"local/{unit}.hl"
    s = read(name)
    write(name, re.sub(r"`[^`]*`",
                       lambda m: re.sub(r"\border\b", "nc_fan_order", m[0]), s))

# Flyspeck's neutral parser state restores the x86 meaning. Both these
# files use the analysis predicate from the port of metric.ml.
for name in ("fan/CFYXFTY.hl", "local/WJSCPRO.hl"):
    write(name, re.sub(r"\beventually\b", "nc_net_eventually", read(name)))

name = "packing/counting_spheres.hl"
s = read(name)
# The simplifier now discharges both finiteness conditions on its own.
old = "ASM_SIMP_TAC[FINITE_EDGE];\n    BY(ASM_MESON_TAC[FINITE_EDGE]);"
assert s.count(old) == 1
s = s.replace(old, "ASM_SIMP_TAC[FINITE_EDGE];")
write(name, s)

# Let the LP arithmetic try to reuse closed HOL multiplication theorems.
# Keep the original conversion available both for misses and with no cache.
name = "../formal_lp/more_arith/prove_lp.hl"
s = read(name)
assert s.count("module Prove_lp = struct") == 1 and s.count("open Arith_int;;") == 1
s = s.replace("module Prove_lp = struct",
              'needs "../../proof/kepler_products.ml";;\nmodule Prove_lp = struct')
s = s.replace("open Arith_int;;",
              "open Arith_int;;\nlet my_real_int_mul_conv = nc_lp_product;;")
write(name, s)

# The nonlinear verifier has already loaded these jHOLLight modules.
# Check that both trees contain the same bodies before sharing them.
def ssr_body(s):
    s = re.sub(r'(?m)^needs "[^"]+";;|^open Ssreflect;;', "", s)
    return s.split()


for lib in ("ssrfun", "ssrbool", "ssrnat"):
    example = f"Examples/{lib}-compiled.hl"
    name = "../jHOLLight/" + example
    arithmetic = f"lib/{lib}.hl"
    assert ssr_body(read(name)) == ssr_body(read("../formal_ineqs/" + arithmetic))
    # The build list and the nested dependencies use different paths.
    for path in (name, example):
        write(path, f'needs "{arithmetic}";;\n')

# lpproc requests the archive by its absolute path. Use the same
# compiled literal as the build list and good_list_archive.
name = "../formal_lp/glpk/lpproc.ml"
s = read(name)
old = 'needs (Filename.concat project_root_dir "formal_graph/archive/archive_all.ml");;'
assert s.count(old) == 1
write(name, s.replace(old, 'needs "../formal_graph/archive/archive_all.ml";;'))

name = "tame/CKQOWSA_3.hl"
s = read(name)
# The current NORM_CROSS gives the square directly. Expose the
# numerator's square first, then use the dot-product identity.
i = s.index("let triangle_height_lemma")
a = s.index("REWRITE_TAC[NORM_POW_2; NORM_CROSS]", i)
b = s.index("REWRITE_TAC[DOT_LSUB; DOT_RSUB;", a)
c = s.index("POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC", b)
s = (s[:a] + "REWRITE_TAC[REAL_POW_DIV; NORM_CROSS] THEN\n"
     "     REWRITE_TAC[NORM_POW_2] THEN\n     " + s[b:c] +
     s[c:].replace("POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC", "POP_ASSUM MP_TAC", 1))
write(name, s)

name = "tame/tame_opposite.hl"
s = read(name)
# Using the implication EQ_SYM as a conditional simp rule makes
# simplification recurse on the reversed equality. Apply it just once.
old = "SIMP_TAC[node_map_injective; EQ_SYM]"
assert s.count(old) == 1
s = s.replace(old, "REWRITE_TAC[node_map_injective] THEN MATCH_ACCEPT_TAC EQ_SYM")
write(name, s)

name = "tame/ssreflect/seq2-compiled.hl"
s = read(name)
# The nonlinear verifier already defined the same sum with ITLIST.
# Derive Seq2's equation for that constant, so the LP code can use it.
old = r"let list_sum = new_definition `list_sum s f = foldr (\a b. f a + b) (&0) s`;;"
assert s.count(old) == 1
s = s.replace(old, r"""let list_sum = prove
 (`!(f:A->real) s. list_sum s f = foldr (\a b. f a + b) (&0) s`,
  GEN_TAC THEN REWRITE_TAC[List_float.list_sum] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST;Seq.foldr]);;""")
write(name, s)

name = "tame/ssreflect/FNJLBXS-compiled.hl"
s = read(name)
# tendsto_real now has free variables. Quantify them for matching
# in the generated ssreflect rewrites.
assert s.count("[tendsto_real]") == 2
s = s.replace("[tendsto_real]", "[GEN_ALL tendsto_real]")
write(name, s)

name = "local/deformation.hl"
s = read(name)
# ASM_SIMP_TAC already discharged graph preservation and fan6.
# The antecedent has reduced to the image containment goal.
old = """[CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[];"""
assert s.count(old) == 1
s = s.replace(old, "[REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[];")
i = s.index("W(MP_TAC o PART_MATCH (lhs o rand) GMLWKPK_SIMPLE")
assert s[i:].count("DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]") == 1
s = s[:i] + s[i:].replace("DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]",
                           "DISCH_THEN ACCEPT_TAC")
write(name, s)

name = "local/HIJQAHA.hl"
s = read(name)
# Both NUXCOEAv2 applications in SCS_5M2_IMP_SCS_5T1 now simplify
# the repeated non-lunar premise before the explicit contraction.
old = r"THEN MATCH_MP_TAC(SET_RULE`(A==> (B/\A1==>C)==>D)==> (A==>(B/\ A1/\A==>C)==>D)`)"
i = s.index("let SCS_5M2_IMP_SCS_5T1")
assert s[i:s.index(";;", i)].count(old) == s.count(old) == 2
s = s.replace(old + "\n", "")
write(name, s)

name = "tame/tame_list.hl"
s = read(name)
# The preceding ASM_SIMP_TAC already proves the size condition.
i = s.index("let next_eln_indexf")
old = '  CONJ2_TAC;\n    BY(ASM_TAC THEN ARITH_TAC);\n'
assert old in s[i:s.index(";;", i)]
s = s[:i] + s[i:].replace(old, "", 1)
# In both proofs marked_translate discharged the marked-loop premise.
old = '  ANTS_TAC;\n    BY(ASM_MESON_TAC[marked_translate]);\n'
for lemma in ("HQYMRTX1_list", "QRDYXYJ_list"):
    i = s.index("let " + lemma)
    assert old in s[i:s.index(";;", i)]
    s = s[:i] + s[i:].replace(old, "", 1)
i = s.index("let is_normal_loop_list")
old = "  ASM_SIMP_TAC[dart_hypermap_of_list;IN_SET_OF_LIST];\n  DISCH_TAC;"
assert old in s[i:s.index(";;", i)]
s = s[:i] + s[i:].replace(old, "  ASM_SIMP_TAC[dart_hypermap_of_list;IN_SET_OF_LIST];", 1)
write(name, s)

name = "tame/reduction4.hl"
s = read(name)
# The membership in the flattened list now simplifies directly.
i = s.index("let next_el_core_last")
old = """  ASM_SIMP_TAC[GSYM Seq.allP;Seq2.mem_flatten];
  DISCH_THEN MATCH_MP_TAC;
  BY(ASM_MESON_TAC[])"""
assert old in s[i:s.index(";;", i)]
s = s[:i] + s[i:].replace(old, "  BY(ASM_SIMP_TAC[GSYM Seq.allP;Seq2.mem_flatten])", 1)
i = s.index("let next_el_core_imp_next_f")
old = "    ASM_SIMP_TAC[GSYM Seq.allP;Seq2.mem_flatten];\n    DISCH_THEN MATCH_MP_TAC;\n    BY(ASM_MESON_TAC[]);"
assert old in s[i:s.index(";;", i)]
s = s[:i] + s[i:].replace(old, "    BY(ASM_SIMP_TAC[GSYM Seq.allP;Seq2.mem_flatten]);", 1)
write(name, s)

(out / "ports.ml").write_text(
    "let nc_fly_ports = [" + ";".join(f'"{f}"' for f in ports) + "];;\n"
)

# Separate geometry test only. Stop immediately before the rewrite
# by the LP theorem. Never register this prefix in the full loader.
s = read("general/the_kepler_conjecture.hl")
prefix, marker, final = s.partition("(* final result *)")
assert marker and "let kepler_conjecture_with_assumptions_and_archive =" in prefix
assert "Linear_programming_results." not in prefix
assert "let tame_nonlinear_imp_kepler_conjecture =" in final
(out / "archive_reduction.ml").write_text(prefix + "\nend;;\n")
