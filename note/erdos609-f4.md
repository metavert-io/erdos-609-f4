# Erdős Problem #609 for four colours: a Lean proof that f(4) = 7

Jon Radoff, 30 November 2026; revised 10 December 2026 for version 1.1.0, which has a smaller certificate for the
(5,3,3) cover (sections 4 to 7). This note is licensed under CC BY 4.0.

## Summary

Let f(n) be the least m such that every colouring of the edges of the complete graph K_{2^n+1} with n colours
contains a monochromatic odd cycle of length at most m. Erdős and Graham asked how f(n) grows
([Erdős Problem #609](https://www.erdosproblems.com/609) [EP]). That question is open, and this note does not
address it. It concerns one value.

The value f(4) = 7 was claimed on 13 November 2026 by the GitHub user ipezygj, with a computer-assisted proof: hand
lemmas and a cube-and-conquer SAT computation whose UNSAT leaves were checked with drat-trim [ipezygj]. We re-verified the
claim independently, and we give a proof of f(4) = 7 in Lean 4 that the Lean kernel checks end to end:

```lean
theorem Erdos609.f_four_eq_seven : Erdos609.f 4 = 7
```

Here `f` is the definition from Google DeepMind's formal-conjectures repository [FC], and the proof uses no axioms
beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). As far as we know this is the first
kernel-checked proof of f(4) = 7. It has not been refereed.

The claim and the first computation are ipezygj's. The lower bound f(4) ≥ 7 follows from a construction of Day and
Johnson [DJ].

## 1. The problem and the formal statement

Every n-colouring of K_{2^n+1} has a monochromatic odd cycle: if every colour class were bipartite, the n
bipartitions would give the 2^n + 1 vertices distinct labels in {0, 1}^n. Erdős and Graham asked how short such a
cycle can be forced to be ([EG], section 6, question (iii)). Chung [Ch, Problem 75] asked whether f(n) is
unbounded, and Day and Johnson proved that it is, with f(n) ≥ 2^(√(2 log₂ n) − O(1)) [DJ]. Janzer and Yip proved
f(n) = O(n^(3/2) 2^(n/2)) [JY], improving the first non-trivial upper bound, O(2^n / n^(1−o(1))), of Girão and
Hunter [GH]. For small n, f(3) = 5 was claimed by Cai [Cai], and IamMikeHelsel has a Lean proof of it [MH].

The formal statement uses these definitions, copied byte for byte from `FormalConjectures/ErdosProblems/609.lean`
at formal-conjectures commit 9097e2f:

```lean
def monochromaticGraph {V : Type*} {n : ℕ} (c : Sym2 V → Fin n) (i : Fin n) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v ↦ c s(u, v) = i)

def MonochromaticHasOddCycleLe (n : ℕ) (m : ℕ) (c : Sym2 (Fin (2 ^ n + 1)) → Fin n) : Prop :=
  ∃ (i : Fin n) (l : ℕ), l ∈ (monochromaticGraph c i).oddCycleLengths ∧ l ≤ m

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (c : Sym2 (Fin (2 ^ n + 1)) → Fin n), MonochromaticHasOddCycleLe n m c}
```

`SimpleGraph.oddCycleLengths` (imported from formal-conjectures' `FormalConjecturesForMathlib`) is the set of
lengths of the odd cycles (`Walk.IsCycle`) of a graph. A colouring is a function on `Sym2 (Fin 17)`; its values on
the diagonal do not matter, since `fromRel` only joins distinct vertices. Because `sInf ∅ = 0` in ℕ, the lower bound
also needs the set in `f` to be non-empty. The proof file shows this for every n (`mono_odd_cycle_le_card`, using
the labelling argument above).

In words, f(4) = 7 says:

* **(upper bound)** every 4-colouring of the edges of K₁₇ has a monochromatic odd cycle of length 3, 5 or 7;
* **(lower bound)** some 4-colouring of the edges of K₁₇ has no monochromatic triangle and no monochromatic pentagon.

## 2. The lower bound

Day and Johnson's construction gives the lower bound. In their language an (r₁, …, r_k)-colouring is one whose
i-th colour class has odd girth at least r_i. Their Lemma 5 (arXiv version 2) turns an
(r₁, …, r_k) rooted round colouring of K_n into an (r₁ + 2, r₂, …, r_k, 2r₁ − 1) rooted round colouring of
K_{2n−1}. Start from the (5, 5) colouring of K₅ by a pentagon and a pentagram, as in their proof of Theorem 2, and
apply the lemma twice, relabelling the colours in between so that the smallest odd girth comes first, as they do:
this gives a (5, 7, 9) colouring of K₉ and then a (7, 7, 9, 9) colouring of K₁₇. Day and Johnson do not state the
value for K₁₇; ipezygj's write-up points out that it follows (it refers to the lemma as Lemma 1).

The Lean file does not formalise this construction. It uses an explicit colouring found by a SAT solver, with colour
classes of 36, 31, 28 and 41 edges, each of odd girth 7 (`Erdos609.f4_witness`). A small checker evaluated by the
kernel shows that no colour class has a closed walk of length 5, which also rules out triangles.
`Erdos609.seven_le_f_four` then gives 7 ≤ f(4).

## 3. The upper bound: outline

Several hand arguments here are ipezygj's [ipezygj, section 2]: the bound on the independence number (their L1),
non-bipartiteness and Lemma 0 with its proof (their L3 and L4), and the case where all colour degrees are 4 (their
profile (4,4,4,4)). Lemmas 1, 2 and 4, the two-blob principle with its finite claims, Lemma G1 and the (5,3,3) cover
were found in this work, partly with Codex and Gemini (section 7); we have not searched the literature for them.

Suppose some 4-colouring of K₁₇ has no monochromatic odd cycle of length at most 7. An odd closed walk contains an
odd cycle that is no longer (`exists_odd_cycle_le`), so no colour class has a closed walk of length 3, 5 or 7. We
call such a graph *short-odd-free* and write N_k(v) for the set of vertices at distance k from v.

1. **The K₉ lemma** (by hand, `k9_lemma`): every 3-colouring of K₉ has a colour class with a closed walk of length
   3, 5 or 7. This is a weak form of f(3) ≤ 5, the upper half of Cai's claim; the file proves it with its own hand
   argument. So every colour class has independence number at most 8: nine vertices spanning no edge of colour i
   would carry a 3-coloured K₉ (ipezygj's L1).
2. **Lemmas about one class.** Let G be a short-odd-free graph on 17 vertices with independence number at most 8.
   * *Lemma 0:* G has a vertex of degree at most 3. G is not bipartite (one side of a bipartition would be an
     independent set of at least 9 vertices), so it has a shortest odd cycle. Its length g is at least 9, it has no
     chord, and every other vertex has at most two neighbours on it, so the degrees on the cycle add up to at most
     2g + 2(17 − g) = 34 < 4g.
   * *Lemma 1:* every degree is at most 6.
   * *Lemma 2:* a vertex of degree 6 has six vertices at distance 2, two at distance 3 and two at distance at least
     4, and these four vertices induce a path p s t q.
   * *Lemma 4:* for a vertex v of degree 5, (|N₂(v)|, |N₃(v)|, number of vertices at distance at least 4) is
     (6,3,2), (5,3,3) or (5,2,4), and in the first case the two vertices at distance at least 4 are adjacent. We call
     this the *type* of v. (The numbering follows the proof file, which has no Lemma 3: an earlier counting lemma
     turned out not to be needed.)
3. **The largest colour degree is 5 or 6.** The four colour degrees at a vertex add up to 16. By Lemma 1 none
   exceeds 6, and if all were at most 4 they would all equal 4, against Lemma 0 (as in ipezygj's profile
   (4,4,4,4)).
4. **The two-blob principle** (`two_blob`). Let s, t be two vertices and k a colour. Suppose there is a set B of 9
   vertices containing s and t on which colour k is used on no pair except possibly {s, t}, and a set A of 10
   vertices containing s and t on which colour k is used on no pair except possibly {s, t}, the pairs joining s to
   i fixed vertices of A, and the pairs joining t to j other fixed vertices of A (the two sets of fixed vertices are
   disjoint; (i, j) is the *pattern*). The other three colours then colour K₉ minus the pair {s, t} on B, and K₁₀
   minus the pattern's pairs on A, without closed walks of length 3, 5 or 7. Claim B (a finite claim about such 3-colourings of K₉ minus one edge) says that s and t have a
   common neighbour in B in every one of the three colours. Claim A(i, j) (a finite claim about K₁₀ minus the pairs
   of pattern (i, j)) says that some one of the three colours has a walk of length 3 or 5 from s to t inside A.
   Joining it with the walk t, z, s of the same colour from Claim B gives a closed walk of length 5 or 7 in one
   colour, a contradiction. With Lemma 2 the principle rules out colour degree 6 (`no_degree_six`, pattern (1,1)).
   With Lemma 4 it rules out a vertex of type (6,3,2) (`no_type632`, patterns (1,1), (1,2) and (2,1)).
5. **Lemma G1** (a finite claim): a short-odd-free graph on 17 vertices with independence number at most 8 and
   maximum degree at most 5, in which every vertex of degree 5 has type (5,2,4), has at most 33 edges. Now all colour
   degrees are at most 5, so some class has at least 136/4 = 34 edges. That class has a vertex of degree 5 (by
   Lemma 0 not all degrees are 4), and by Lemma G1 some vertex of degree 5 has type (6,3,2) or (5,3,3). Type
   (6,3,2) is ruled out by step 4, so some vertex has type (5,3,3).
6. **The (5,3,3) cover** (a finite claim): after the frame and lex-leader normal form below, 32 graphs with such a
   vertex remain, and each contains a two-blob configuration of pattern (1,2) or (2,2). Claims A(1,2), A(2,2) and B
   rule these out (`case533_of_cover`).

So no such colouring exists, and f(4) ≤ 7 (`Erdos609.f_four_le_seven`).

## 4. How the finite claims are proved in Lean

Six statements in the outline are finite: Claims A(1,1), A(1,2), A(2,2) and B, Lemma G1 and the (5,3,3) cover. Each
quantifies over all colourings or graphs on 9, 10 or 17 vertices. For each, the Lean file contains:

* a generator, written in Lean, that produces a CNF formula;
* a proof that a counterexample, put into a symmetry normal form, gives an assignment satisfying every generated
  clause (`gen_sound` for the blob claims, `ggen_sound` for the graph claims). The normal forms are proved in Lean
  too: cube labels, side flips and colour permutations for the blob claims; for the graph claims, a frame of
  distance layers around a vertex and a lex-leader condition on the edge vector;
* one or more LRAT refutations of the formula, stored as data, together with a run of an LRAT checker written in
  Lean. The checker has soundness proofs for each input format it reads (`check_sound`, and `checkI_sound`,
  `checkRS_sound`, `checkSeg_sound` and `checkFin_sound` for clauses generated in Lean, renamed variables and
  segments), and the kernel evaluates the run through `decide +kernel`.

There are 34 certificates: 32 for the blob claims (1 + 3 + 6 + 22), one for Lemma G1 and one for the cover. They
were found with CaDiCaL [CaD], trimmed with lrat-trim [LT] and pre-checked with the verified checker cake_lpr [CL];
as trimmed binary LRAT files they total 1,585,801 bytes, and the proof file stores them as packed numbers. The
cover's has the most hints: 67,642 hints and 278,944 bytes since version 1.1.0, against 96,262 hints and 559,856
bytes in version 1.0.0. The smaller one was found by proof-compiler [PC], which solved the cover's formula again
restricted to the clauses that the previous proof used as hints, twice; it uses 2,599 of the formula's 71,237
clauses and refutes the unchanged formula, so it adds nothing to what is trusted. The Lean proof trusts none of
these tools: every clause is regenerated inside Lean and every proof step is re-checked by the kernel. The checker
is written with recursors and the kernel's primitive natural-number operations, so that the kernel can evaluate it
efficiently. In the default (*segmented*) proof file the two long certificates are split into 3 and 9 declarations
joined by explicit interface clauses (`checkSeg_sound`), which lowers the peak memory of the check.

## 5. What is trusted, and how to check it

* `#print axioms Erdos609.f_four_eq_seven` lists `propext`, `Classical.choice` and `Quot.sound` only. The proof
  contains no `sorry`, no `native_decide` and no added axioms.
* Trusted: the Lean 4 kernel (version 4.33.1, including its built-in arithmetic on natural-number literals);
  Mathlib at commit 0df444a, the version that formal-conjectures pins; and the formal-conjectures statement at commit
  9097e2f, consisting of the three definitions above (copied into the proof file, and compared with the pinned
  upstream file by the reproduction script) and the imported `SimpleGraph.cycleLengths` and `oddCycleLengths`. The
  definitions are copied rather than imported because the upstream file imports all of formal-conjectures' support
  library and states the open problem with `sorry`. Since the proof file declares the same names, it cannot be
  imported in the same Lean file as formal-conjectures' `609.lean`.
* Not trusted: CaDiCaL, lrat-trim, cake_lpr, proof-compiler [PC] (which found the cover's certificate), the Python
  scripts that produced the certificates and data, and the computers that ran them.
* Re-checks: `leanchecker`, which ships with Lean, replayed every declaration of the compiled proof through the
  kernel again. This guards against declarations that reach the environment without a kernel check. It uses the
  same kernel, so it is not an independent implementation; independent kernels such as lean4lean were not run.
* Cost on one 2026 Apple-silicon desktop with little else running (version 1.1.0): the segmented file (1,900 KiB)
  builds in about 5.3 minutes with a peak of 11.3 GB, of which about 5.7 GB is `import Mathlib`. The variant with
  each certificate in one declaration (1,583 KiB) builds in about 4.5 minutes with a peak of 17.1 GB. leanchecker
  replays the segmented module in 3 minutes (8.5 GB). On the same day version 1.0.0 took 5.6 minutes and 13.6 GB,
  5.4 minutes and 18.7 GB, and 3.5 minutes (8.7 GB); with other jobs running, its builds had taken up to twice as
  long.

The repository's `reproduce.sh` builds the proof with the pinned toolchain and libraries and prints the axioms. It
compares the copied definitions with the pinned formal-conjectures file and checks the SHA-256 sums of the sources.

## 6. How the proof was found

The work began as a re-verification of ipezygj's computation. We wrote our own CNF encoder (the claimant's scripts
were read but not run), used the same 33 degree profiles of the vertex of largest colour degree, and checked an LRAT
proof of every case with cake_lpr. That took about 30 CPU-hours of solving; the claimant reports 372.6. The UNSAT
cores of those proofs showed that the contradictions live in single colour classes and around the vertex of largest
degree. This led to Lemmas 1, 2 and 4 and to a split by degree frames, which shrank the certificates from
39.6 GB (the smallest proof for each profile case) to 228 MB. The two-blob principle and Lemma G1 then brought them
to about 1.5 MB, small enough to replay in the kernel. Finally the encoders and the normal forms were proved in
Lean, which removes the SAT tools from the trusted base; for this the certificates were solved again for the
formulas that the Lean generators produce, which gave 1.87 MB of certificates. In version 1.1.0 the smaller cover
certificate from proof-compiler [PC] brought this to the 1.59 MB of section 4. The Lean proof uses only this last
route; the profile computation and the intermediate certificates were checks along the way. These sizes and times
come from our records of the computation; the certificates themselves are in the proof files.

## 7. Credits

* **ipezygj**: the claim f(4) = 7, the original SAT computation, and the hand arguments named at the start of
  section 3 [ipezygj].
* **Day and Johnson**: the construction that gives f(4) ≥ 7 [DJ].
* **Cai**: the claim f(3) = 5 [Cai]. **IamMikeHelsel**: a Lean proof of f(3) = 5 [MH], which we have not compiled.
* **The formal-conjectures project** (Google DeepMind and contributors): the formal statement [FC].
* **Thomas Bloom's erdosproblems.com**: the problem's page and numbering [EP].
* **Tools**: cake_lpr (Yong Kiam Tan and the CakeML developers) [CL]; CaDiCaL (Armin Biere and co-authors) [CaD];
  lrat-trim (Armin Biere and Florian Pollitt) [LT]; proof-compiler, whose `core` + `core` pipeline found the cover's
  certificate in version 1.1.0 [PC].
* **Codex (OpenAI) and Gemini (Google)**, asked for lemmas: both proposed the bound Δ ≤ 6 (Lemma 1, which the UNSAT
  cores also showed) and the cube labelling used as a normal form. Codex proposed Claim B, which we also found
  independently. Gemini proposed Lemma G1, and observed that the heavy (5,3,3) graphs are few, which led to the
  (5,3,3) cover. Both also reviewed this note and the formal statement.

## 8. How this was made

Jon Radoff directed an AI agent pipeline that produced the computations, the Lean proof and this note. Claude Code
(Anthropic) wrote the encoders, the new lemmas and the Lean development (including Lean proofs of the arguments taken
from ipezygj's write-up) and ran the computations. A separate agent
instance audited the trusted base. OpenAI's Codex and Google's Gemini proposed lemmas and reviewed the formal
statement and this note as blind referees. Jon Radoff is responsible for the result. Please report errors as issues
on the repository.

## References

* [EG] P. Erdős and R. L. Graham, On partition theorems for finite graphs, in *Infinite and Finite Sets* (Colloq.,
  Keszthely, 1973), Colloq. Math. Soc. János Bolyai 10, 1975, 515–527.
* [EP] T. F. Bloom, Erdős Problem #609, https://www.erdosproblems.com/609.
* [Ch] F. R. K. Chung, Open problems of Paul Erdős in graph theory, *J. Graph Theory* 25 (1997), 3–36;
  doi:10.1002/(SICI)1097-0118(199705)25:1<3::AID-JGT1>3.0.CO;2-R.
* [DJ] A. N. Day and J. R. Johnson, Multicolour Ramsey numbers of odd cycles, *J. Combin. Theory Ser. B* 124 (2017),
  56–63; doi:10.1016/j.jctb.2016.12.005; arXiv:1602.07607.
* [GH] A. Girão and Z. Hunter, Monochromatic odd cycles in edge-coloured complete graphs, arXiv:2412.07708 (2024).
* [JY] O. Janzer and F. Yip, Short monochromatic odd cycles, *Math. Proc. Cambridge Philos. Soc.* 181 (2026),
  781–788; doi:10.1017/S0305004125101801; arXiv:2506.14910.
* [ipezygj] ipezygj, *f(4) = 7 for Erdős problem #609 (computer-assisted)*,
  https://github.com/ipezygj/erdos609-f4 (commit 58472a0, 13 November 2026).
* [Cai] J. Cai, proof claim for f(3) = 5, erdosproblems.com forum (thread 609, proof claim 349), 25 September 2026;
  recorded at https://github.com/plasma-ai/erdos (problem E0609, commit 6ca84ee).
* [MH] IamMikeHelsel, `Erdos609.f_three : f 3 = 5`, https://github.com/IamMikeHelsel/lean-erdos-proofs
  (`ErdosProofs/Erdos609.lean`, commit 7915ff4, 18 October 2026).
* [FC] Google DeepMind, formal-conjectures, `FormalConjectures/ErdosProblems/609.lean`,
  https://github.com/google-deepmind/formal-conjectures (commit 9097e2f).
* [CL] Y. K. Tan and the CakeML developers, cake_lpr, a verified LRAT/LPR proof checker produced with the CakeML
  compiler, https://github.com/tanyongkiam/cake_lpr (commit 033aad5 used); source in
  https://github.com/CakeML/cakeml (`examples/lpr_checker`).
* [CaD] CaDiCaL, https://github.com/arminbiere/cadical (version 3.1.0 used); tool paper: F. Pollitt, M. Fleury,
  K. Fazekas, N. Froleyks, A. Schidler, D. Schreiber and A. Biere, CaDiCaL 3.0, SAT 2026,
  doi:10.4230/LIPIcs.SAT.2026.28.
* [LT] A. Biere and F. Pollitt, lrat-trim, https://github.com/arminbiere/lrat-trim (version 0.2.1-rc3, commit
  4231949 used).
* [PC] J. Radoff, proof-compiler: an optimizing compiler for checkable proofs of finite combinatorial claims,
  https://github.com/metavert-io/proof-compiler (version 1.0.0; its `core` + `core` pipeline, best of 12 solver
  seeds).
