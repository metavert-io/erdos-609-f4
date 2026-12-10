# Erdős Problem #609 for four colours: f(4) = 7 in Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24702000.svg)](https://doi.org/10.5281/zenodo.24702000)

**Claim.** Every colouring of the edges of the complete graph K₁₇ with four colours contains a monochromatic odd
cycle of length at most 7, and some 4-colouring contains none of length at most 5. In the notation of
[Erdős Problem #609](https://www.erdosproblems.com/609), f(4) = 7.

```lean
theorem Erdos609.f_four_eq_seven : Erdos609.f 4 = 7
-- 'Erdos609.f_four_eq_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Status.** A Lean 4 proof checked end to end by the Lean kernel, for the definition of `f` in Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/609.lean`).
It has **not** been refereed. It settles only the case n = 4: Problem #609 asks how f(n) grows with n, and that
question remains open.

**Credit.** The claim f(4) = 7 and its first proof, by hand lemmas and a SAT computation, are due to
[ipezygj](https://github.com/ipezygj/erdos609-f4) (13 November 2026). This repository is an independent
re-verification and, as far as we know, the first kernel-checked proof. The lower bound f(4) ≥ 7 follows from a
construction of Day and Johnson (2017). The full argument and the credits are in
[`note/erdos609-f4.md`](note/erdos609-f4.md).

## The proof in six lines

1. *Lower bound:* an explicit 4-colouring of K₁₇ with no monochromatic odd cycle shorter than 7, checked in the
   kernel. (Day and Johnson's construction gives one whose colour classes have odd girths at least 7, 7, 9 and 9.)
2. *Reduction:* a counterexample to the upper bound is a 4-colouring of K₁₇ in which no colour class has a closed walk
   of length 3, 5 or 7. By the K₉ lemma, proved by hand, every class has independence number at most 8 (as in
   ipezygj's write-up).
3. *Hand lemmas* about such a class on 17 vertices: a vertex of degree at most 3 (from ipezygj's write-up), maximum
   degree at most 6, and the layer structure around vertices of degree 6 and 5. They force the largest colour degree
   to be 5 or 6.
4. *Two-blob principle:* small finite claims about 3-colourings of K₉ and of K₁₀ minus a few edges (Claims B,
   A(1,1) and A(1,2)) exclude colour degree 6 and the degree-5 layer type (6,3,2).
5. *Lemma G1* (a finite claim) leaves a degree-5 vertex of type (5,3,3), and the *(5,3,3) cover* (another finite
   claim, used with Claims A(1,2), A(2,2) and B) excludes it.
6. *The six finite claims are proved in Lean:* CNF generators written in Lean with soundness proofs, normal forms
   proved in Lean, and 34 LRAT certificates (1.59 MB) replayed by an LRAT checker written and proved sound in Lean,
   which the kernel evaluates with `decide +kernel`.

## Checking it

Requirements: [elan](https://github.com/leanprover/elan) (it installs the pinned Lean 4.33.1), git and curl; about
12 GB of free memory for the default proof (about 18 GB for `--single`) and about 8 GB of disk. `lake` downloads
Mathlib's build cache, so Mathlib is not compiled.

```
./reproduce.sh               # the segmented proof (default): about 5.5 minutes, 11.3 GB peak memory
./reproduce.sh --single      # each certificate in one declaration: about 5 minutes, 17.1 GB peak memory
./reproduce.sh --leanchecker # also replay the compiled proof through the kernel: 3 more minutes, 8.5 GB
```

Times are for one 2026 Apple-silicon desktop with little else running, and do not include downloading dependencies;
a complete run of `./reproduce.sh --leanchecker` in a fresh clone, with Mathlib's build cache already on the
machine, took 9.3 minutes there. With other jobs running, the same machine took up to twice as long. The script:

1. checks the SHA-256 sums of the sources and build files against `SHA256SUMS`;
2. fetches the dependencies pinned in `lake-manifest.json` (formal-conjectures 9097e2f, which pins Mathlib 0df444a)
   and Mathlib's build cache;
3. compares the three definitions copied into the proof with the pinned formal-conjectures file, byte for byte;
4. builds the proof with `lake build`, which runs the Lean elaborator and kernel on every declaration;
5. prints the statement and its axioms, and fails unless the theorem has type `Erdos609.f 4 = 7` and the axioms are
   exactly `propext`, `Classical.choice` and `Quot.sound`;
6. with `--leanchecker`, replays every declaration of the compiled module through the kernel again;
7. checks the SHA-256 sums again, so nothing changed during the run.

It ends with `REPRODUCTION OK`, and its exit status is non-zero if any step fails. The heavy steps run under `nice`.

## What is trusted

* The Lean 4 kernel (v4.33.1), including its built-in arithmetic on natural-number literals.
* Mathlib at commit 0df444a, the version formal-conjectures pins.
* The formal statement from formal-conjectures at commit 9097e2f: the definitions `monochromaticGraph`,
  `MonochromaticHasOddCycleLe` and `f`, copied verbatim into the proof file, and `SimpleGraph.cycleLengths` and
  `SimpleGraph.oddCycleLengths`, imported from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean`.
  The definitions are copied rather than imported because `FormalConjectures/ErdosProblems/609.lean` imports all of
  formal-conjectures' support library and states the open problem with `sorry`; the copy keeps the build to Mathlib
  plus one small module, and `reproduce.sh` compares it with the pinned upstream file. Because the proof file declares
  the same names, it cannot be imported in the same Lean file as formal-conjectures' `609.lean`.

Not trusted: the SAT solver (CaDiCaL), the proof trimmer (lrat-trim) and the verified checker (cake_lpr) used to find
and pre-check the certificates, proof-compiler (which found the cover's certificate) and the scripts that generated
the data. Every clause is regenerated inside Lean and every proof step is re-checked by the kernel. The proof uses no
`sorry`, no `native_decide` and no added axioms.

## Layout

| path | what |
|---|---|
| `proof/Erdos609_f4_eq_seven_seg.lean` | the proof (default), with the two long certificates split into segments |
| `proof/Erdos609_f4_eq_seven.lean` | the same proof with each certificate in one declaration |
| `note/erdos609-f4.md` | the note: the argument, the trusted base, how the proof was found, credits, references |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | the pinned toolchain and dependencies |
| `reproduce.sh`, `SHA256SUMS` | the reproduction script and the checksums it verifies |
| `scripts/check-public.sh` | the pre-publication privacy check used for this repository |

Each proof file is one Lean module built from parts marked `-- ===== Name =====`: the LRAT checker and its soundness
proof (`E609Lrat`); the hand lemmas, the K₉ lemma and the reduction (`E609Odd`); the blob CNFs, their normal form and
Claims A(1,1), A(1,2), A(2,2) and B (`E609BlobEnc`, `E609BlobNF`, `E609Claim*`); the graph CNFs, their soundness, the
frame and lex-leader normal form, Lemma G1 and the (5,3,3) cover (`E609GraphEnc`, `E609GraphSound`, `E609GraphNF`,
`E609G1data`, `E609CoverCfg`, `E609CoverCfgs`, `E609Cover`); and the final theorems (`E609Final`). The segmented file
adds the segment checker (`E609Seg`) and replaces `E609G1data`, `E609Cover` and `E609Final` by `E609Insts`,
`E609G1seg`, `E609G1`, `E609CovSeg`, `E609Cov2` and `E609Final2`.

## Changes in 1.1.0

Version 1.1.0 (10 December 2026) replaces the certificate of the (5,3,3) cover, the largest of the 34, by a smaller
one: 67,642 LRAT hints instead of 96,262. It was found by the `core` + `core` pipeline of
[proof-compiler](https://github.com/metavert-io/proof-compiler): the cover's CNF is solved again restricted to the
clauses that the previous proof used as hints (3,311 of its 71,237 clauses), and then once more (2,882 clauses),
keeping at each step the smallest proof of 12 solver seeds. Nothing new is trusted: the claim, the CNF generator and
its soundness proof, the normal form and the checker are unchanged, and the new certificate uses 2,599 clauses of the
same CNF, all of which the old certificate used too. With its clause ids mapped back to the full CNF it is 278,944
bytes of trimmed binary LRAT (the old one: 559,856), and cake_lpr verifies it against the unchanged CNF. Only the
cover's data in the proof files changed: `E609CovSeg` (now 9 segments instead of 13) and the certificate in
`E609Cover`.

Time and peak memory on the same machine on the same day, one run each:

| | version 1.0.0 | version 1.1.0 |
|---|---|---|
| `lake build`, segmented proof (default) | 334 s, 13.6 GB | 318 s, 11.3 GB |
| `lake build`, single-declaration proof | 325 s, 18.7 GB | 274 s, 17.1 GB |
| `leanchecker`, segmented module | 211 s, 8.7 GB | 181 s, 8.5 GB |
| the cover's certificate alone (`certCov` in a file of its own, including 5.7 GB of imports) | 68.7 s, 19.3 GB | 48.0 s, 16.1 GB |

## Prior work and credit

* ipezygj (13 November 2026): the claim f(4) = 7 and the original computation: hand lemmas, a normal form and
  cube-and-conquer SAT over 33 degree profiles (one profile closed by hand, every UNSAT leaf of the others checked
  by drat-trim). Several hand arguments in this proof are theirs; the note says which.
* Erdős and Graham (Colloq. Math. Soc. János Bolyai 10, 1975, section 6, question (iii)): the question; Chung
  (J. Graph Theory 25, 1997, Problem 75): is f(n) unbounded?
* Day and Johnson (J. Combin. Theory Ser. B 124, 2017): f(n) → ∞, answering Chung's question, and the construction
  that gives f(4) ≥ 7.
* Girão and Hunter (arXiv:2412.07708) and Janzer and Yip (Math. Proc. Cambridge Philos. Soc. 181, 2026;
  arXiv:2506.14910): upper bounds on f(n).
* Cai (25 September 2026): the claim f(3) = 5. IamMikeHelsel (18 October 2026): a Lean proof of f(3) = 5.
* The formal-conjectures project: the formal statement. Thomas Bloom's erdosproblems.com: the problem's page.
* cake_lpr (Yong Kiam Tan and the CakeML developers), CaDiCaL (Armin Biere and co-authors) and lrat-trim (Armin
  Biere and Florian Pollitt): tools used to find and pre-check the certificates.
* [proof-compiler](https://github.com/metavert-io/proof-compiler) (version 1.0.0): its `core` + `core` pipeline found
  the cover's certificate in version 1.1.0 (see [Changes in 1.1.0](#changes-in-110)).
* Codex (OpenAI) and Gemini (Google) proposed lemmas, among them Lemma G1 (Gemini) and the bound Δ ≤ 6 (both). The
  note gives details.

## How this was made

Jon Radoff directed an AI agent pipeline that produced the computations, the Lean proof and the note. Claude Code
(Anthropic) wrote the encoders, the new lemmas and the Lean development (including Lean proofs of the arguments taken
from ipezygj's write-up) and ran the computations. A separate agent
instance audited the trusted base. OpenAI's Codex and Google's Gemini proposed lemmas and reviewed the formal
statement and the note as blind referees. Jon Radoff is responsible for the result. Please report errors as issues
on this repository.

## How to cite

Jon Radoff, *Erdős Problem #609 for four colours: f(4) = 7 in Lean*, v1.1.0 (2026), Zenodo, all versions:
doi:[10.5281/zenodo.24702000](https://doi.org/10.5281/zenodo.24702000) (v1.1.0: [10.5281/zenodo.25062632](https://doi.org/10.5281/zenodo.25062632); v1.0.0: [10.5281/zenodo.24702001](https://doi.org/10.5281/zenodo.24702001)). See also `CITATION.cff`.

## Licences

The Lean sources, build files and scripts are under the MIT License, © 2026 Metavert LLC (`LICENSE`). The three
definitions copied from formal-conjectures (marked in the proof files) are © The Formal Conjectures Authors, under
the Apache License 2.0. The note is © 2026 Jon Radoff under CC BY 4.0 (`LICENSE-note.md`).
