<div align="center">

# Resolution of the Golden-Window Conjecture

</div>

> [!IMPORTANT]
> The paper is a preprint and has not been peer-reviewed.

Source, PDF and verification scripts of the paper "Resolution of the Golden-Window Conjecture and Related Results on β-Transformations with a Hole and on the Trinity-Infinity Series II Game".

[日本語](README.md) ｜ **English**

The paper is on Figshare. Its DOI is [`10.6084/m9.figshare.35050300`](https://doi.org/10.6084/m9.figshare.35050300).
The archive of this repository (v1.0.0) is on Zenodo. Its DOI is [`10.5281/zenodo.24382288`](https://doi.org/10.5281/zenodo.24382288), and the DOI common to all versions is [`10.5281/zenodo.24382287`](https://doi.org/10.5281/zenodo.24382287).
To cite the paper, use the Figshare DOI, not the Zenodo one.
The number was received from the owner on 2026-11-18.
The content of the Figshare record it points to has not been checked.
It is a separate item, not a new version of the Figshare preprint of 2026-10-13 (`10.6084/m9.figshare.34419198`).

On 2026-12-21 a revised version of the paper was published on Hexagon.
Its identifier is [`hexagon:2612.04870v1`](https://hexagonmath.org/2612.04870v1); it has no DOI.
It passed moderation and has not been peer reviewed.
It takes in the corrections the moderators asked for, so its text is not the same as the Figshare paper.
The Figshare paper and its PDF are unchanged.
The Hexagon page states the origin of the text as primarily AI-generated, with some parts checked and understood by a human.
The disclosure of v1 named only Claude Code and Lean 4 as tools; it left out Muse (Meta), used for the second round of the revision.
A version that corrects the disclosure, [`hexagon:2612.04870v2`](https://hexagonmath.org/2612.04870v2), dated 2026-12-21, has been published; it is the current version.
Its author comments say that the only other change is that the cross-list now shows math.CO alone.

On 2026-12-26 the PDF of v2 was also posted on the alphaXiv AI Track ([`2612.golden-window-beta-transformations-trinity-game`](https://www.alphaxiv.org/abs/2612.golden-window-beta-transformations-trinity-game)).
The AI Track is the track for papers written mostly by language models. The paper has not been peer reviewed there.
The same day, alphaXiv assigned the DOI [`10.83249/rkka-9r19`](https://doi.org/10.83249/rkka-9r19). It is registered with DataCite, and it was checked through the DataCite API the same day.
To cite the paper, use the DOI of the Zenodo copy, as before.
Muse posted it from the owner's account, and the owner gave the ID the same day.
The author page is <https://www.alphaxiv.org/@takuya-nemoto>.

On 2026-12-03 the owner posted an entry for the golden-window conjecture on MathDB, a database of mathematical problems.
It is at <https://mathdb.com/p/kdb4a195de78/golden-window-conjecture-measure-and-dimension-of-a-fractal>.
The owner gave this URL on 2026-12-15.
Until then this README gave the URL recorded on 2026-12-03, with `/p/414882/`.
Whether the old URL still opens has not been checked.
Having an entry on MathDB does not mean that its mathematics has been checked.
The status of the entry is the claim of the person who posted it.
On 2026-12-15 the owner posted a solution to that entry.
The solution cites the formalisation in `lean/` and `Submission.lean` at the root.
It also says that the Lean statements are about the survivor set S, and that the step to the payoff set Tδ is in the paper only.
MathDB does not check the Lean proof cited in a solution automatically.
The solution, too, is the claim of the person who posted it.

## The second paper: joint continuity for the hole at 0 (β > 1)

`continuity/` holds the source, PDF, scripts and outputs of a second paper, "Joint Continuity in (β, t) of the Hausdorff Dimension of Survivor Sets of β-Transformations with a Hole at 0, for All β > 1".
It will not be deposited on Figshare. On 2026-11-19 the owner judged it nearly the same as the paper above. It is kept here as a record only.
Its DOI has not been received.
It is not a new version of the paper above (`10.6084/m9.figshare.35050300`).
The source and PDF of the paper above are unchanged.

Theorem E of the paper above proved joint continuity for β ≤ 2, assuming Theorem 1.4 of Lu, Steiner and Zou.
The second paper proves an inner approximation (Theorem IA) for lexicographic shifts on any finite alphabet, by symbolic means only.
Its main step is a support lemma.
From it follow the continuity of the entropy h(Σ_{a,b}) in (a, b) (Corollary C) and the joint continuity of (β, t) ↦ dim_H K_β(t) on (1, ∞) × [0, 1) (Corollary E).
Corollary E is conditional on three inputs.
The first is Lemma 6.2 of Allaart and Kong, which they deduce from Raith (Raith's paper was not read).
The second is Lemmas 4.1 and 4.2 of the same paper.
The third is Theorem 7.1 of the paper above, which has had no outside referee.
It no longer depends on Theorem 1.4 of Lu, Steiner and Zou.

| Result | Status |
| --- | --- |
| Corollary C, M = 1 | known (Labarca–Moreira, as quoted by Lu–Steiner–Zou) |
| Corollary C, M ≥ 2 | probably known (plausibly follows from Bandtlow–Rugh Thm. 1.2; Raith not read) |
| Continuity in t for fixed β | known for β ∈ (1, 2) (Kalle–Kong–Langeveld–Li Prop. 2.5) |
| Theorem IA (proof by the support lemma) | not found in the texts read |
| Corollary E (joint continuity, β > 1) | conditional; not found in the texts read; Allaart–Kong Remark 1.2 calls it unknown |

The three checks each result passed are in `continuity/REFEREE.md`.
The paper has 12 pages.

## About the paper

In a three-player repeated game with discount factor 1/φ < δ < 2/3, the pure-strategy equilibrium payoffs on one edge form a fractal.
The Figshare preprint `10.6084/m9.figshare.34419198` (2026-10-13) stated the golden-window conjecture about this set.
That preprint is frozen and keeps the conjecture as a conjecture.
This paper is a separate record that resolves it and adds results on the underlying open dynamical system.

Up to scaling, the set is the survivor set of the greedy β-transformation y ↦ βy mod 1, β = 1/δ, with the hole (t(β), 1), t(β) = (2 − β)/(β − 1).
This observation is not new mathematics.
Measure zero, the dimension formula and the bound dim < 1 are special cases of Lu, Steiner and Zou, Theorem 1.2 and Proposition 2.5.
The paper gives elementary proofs and credits these results to them.

## What is known and what is new

This is the status table of the paper (Status of each result).
"New" means "not found in the texts read", and nothing more is claimed.

| Result | Status |
| --- | --- |
| Measure zero (Proposition 8) | known (Lu–Steiner–Zou Prop. 2.5; Rényi, Parry) |
| Dimension formula and dim < 1 | known (Lu–Steiner–Zou Thm. 1.2) |
| Monotonicity, continuity and end limits along the curve | not found in the texts read |
| Theorems A and B (end rates), C (devil's staircase and plateaus), D (why 1/φ appears twice) | not found in the texts read |
| Exposed edges, the universal window, windows of linear dilemmas | not found in the texts read (application) |
| Theorem E (joint continuity for the hole at 0, β ≤ 2) | conditional on Lu–Steiner–Zou Thm. 1.4 |
| Entropy identity for lexicographic shifts on finite alphabets | map-level form due to Oliveira; a symbolic proof is given |
| The Trinity-Infinity papers checked, and the Series II game | the table of that part separates known results, results not found, and a result proved only at nine values. On 2026-12-01 the draft [trinity-ii-game](https://github.com/cpsbvbng26-dotcom/trinity-ii-game) (not peer reviewed, no DOI) proved that equality on the whole interval [1/2, 1/√2]. The paper and the Figshare version are unchanged |

## Contents

| Path | Contents |
| --- | --- |
| `paper/` | LaTeX source and the built PDF |
| `scripts/curve/` | numbers along the golden curve (Theorems A–E, the table of Proposition 9) |
| `scripts/edges/` | the generalization and the window tables |
| `scripts/symbolic/`, `scripts/symbolic-referee/` | the section on lexicographic shifts; the latter was written separately for the internal check (run with Claude Code; not peer review) |
| `scripts/trinity/` | the part on the Trinity-Infinity papers and the Series II game |
| `expected/` | the output of each script; the checks compare byte for byte |
| `verification/` | the checks |
| `figshare/` | the five items for Figshare and the script that makes them |
| `continuity/paper/` | LaTeX source and built PDF of the second paper |
| `continuity/scripts/`, `continuity/expected/` | the scripts behind the numbers of the second paper, and their outputs |
| `continuity/REFEREE.md` | the record of the internal check of the second paper (run with Claude Code; not peer review) |
| `lean/` | a formalisation in Lean 4 (Theorem 3.2(3) and Theorems A–D of §4; `lean/README.md`, in Japanese, gives the contents and the status) |
| `Submission.lean`, `lakefile.lean`, `lean-toolchain`, `lake-manifest.json` | the settings that build `lean/` from the root, and the Lean file for the solution field of MathDB |

`verification/check_numbers.py` compares each number in its table with the output of the script named for it, and it fails on any decimal printed with three or more places that has no entry.
Decimals with fewer places and integers are compared only where the table lists them.
`verification/check_numbers_continuity.py` does the same for the second paper, and also fails on any number of the form m·10^{e} that has no entry.

```
python3 -m pip install -r requirements.txt
python3 verification/run_scripts.py
python3 verification/check_numbers.py
python3 verification/check_numbers_continuity.py
python3 verification/check_text.py
python3 verification/check_copies.py
python3 verification/check_figshare.py
python3 verification/check_lean.py
python3 verification/check_lean_defs.py
```

## Formalisation in Lean 4

`lean/` holds a formalisation of the new parts of the paper in Lean 4 with Mathlib.
Theorem 3.2(3) (strict monotonicity, continuity and the two end limits of the dimension of S along the curve) is proved with no `sorry`.
The part of that theorem about Tδ is not formalised.
Theorems A–D of §4 are also proved with no `sorry`.
What is not a new result of the paper (special cases of the theorem of Lu, Steiner and Zou, the change of variables of §2.2, and the definition of z*(δ) in §2.3) is not proved but stated as `axiom`s.
Which `axiom`s a theorem depends on is shown by `#print axioms` and checked by `lean/Audit.lean`.
The `lean` job of the CI runs the build and the audit.
`verification/check_lean.py` checks the shape of that folder without building it.
`verification/check_lean_defs.py` transcribes some of the Lean definitions (from the forced path to h) into Python and checks that they give the numbers printed in the paper.
The points a sceptical reader could attack, and the answers, are in the section 「突かれやすいところと守り」 of `lean/README.md` (in Japanese).

`Submission.lean` at the root is there for the solution field of MathDB (Lean proof on GitHub), which asks for a public repository with `Submission.lean` at the root.
It restates the three claims of the conjecture (measure zero, dimension in (0,1), monotonicity, continuity and end limits of the dimension) from the theorems of `lean/`.
The first two are the `axiom`s themselves; only the third is a proof.
All are statements about the survivor set S; the payoff set Tδ of the conjecture is not defined.
The root `lakefile.lean` builds the same files of `lean/`.
`lean-toolchain` and `lake-manifest.json` are identical to those in `lean/`.

A short technical report on the scope, axioms, audit and limits of this formalisation is deposited on Figshare as a preprint, together with a bundle of `lean/` and the root Lean settings, with DOI [`10.6084/m9.figshare.35335351`](https://doi.org/10.6084/m9.figshare.35335351).
The owner reserved the DOI on 2026-12-16 and published the record the same day (Japan time).
The Figshare API and DataCite show it as public (DataCite state: findable), and the two uploaded files match the ones built here, MD5 for MD5.
The record's title differs from the title of the report PDF (the record reads "Lean 4 formalisation of the resolution of the golden-window conjecture (Theorem 3.2(3) and Theorems A–D)").

## Items for Figshare (figshare/)

`figshare/` holds five items for Figshare on the golden-window conjecture.
They are a figure, a dataset, the scripts, a poster and slides.
All are made by `figshare/build.py` and are not edited by hand.
The dataset has 11 CSV files.
Every value is the string printed by a script in `expected/`.
The scripts are a zip made by `git archive` from commit `c2a47fd`; it holds 95 files.
The poster is A0 portrait, 1 page.
There are 11 slides.
The poster and the slides follow the status table of the paper.
Results that are special cases of Lu, Steiner and Zou are credited to them.
Results along the curve and the applications are described as not found in the texts read, and nothing more is claimed.
Theorem E is marked conditional.
The text for the Figshare fields is in `figshare/METADATA.md`.
Deposit on Figshare is done from the owner's account, which Claude cannot reach.
The owner deposited the five items on Figshare on 2026-11-24.
The DOIs were read from DataCite the same day, and the owner agreed to their being written here.

| Item | Figshare type | DOI |
| --- | --- | --- |
| Figure | Image | [`10.6084/m9.figshare.35094328`](https://doi.org/10.6084/m9.figshare.35094328) |
| Dataset | Dataset | [`10.6084/m9.figshare.35094355`](https://doi.org/10.6084/m9.figshare.35094355) |
| Scripts | Software | [`10.6084/m9.figshare.35094370`](https://doi.org/10.6084/m9.figshare.35094370) |
| Poster | Poster | [`10.6084/m9.figshare.35094385`](https://doi.org/10.6084/m9.figshare.35094385) |
| Slides | Presentation | [`10.6084/m9.figshare.35094490`](https://doi.org/10.6084/m9.figshare.35094490) |

`verification/check_figshare.py` checks that a rebuild gives the same bytes, that the CSV files agree with `expected/`, and the wording and counts.

## The three checks each result passed

In the internal check (run with Claude Code; not peer review), each part was put through three checks.
The first is a re-derivation of the proof.
The second and third are the scripts below.

| Result | Second (evaluating the formula) | Third (a computation that does not use it) |
| --- | --- | --- |
| Reduction to the β-transformation | `curve/membership.py` (exact rationals) | `edges/examples.py` (three roots and word counts) |
| Measure zero (Proposition 8) | `edges/check_misc.py` (hole sizes) | `edges/check_dichotomy.py` (shrinking lengths) |
| Proposition 9 | `edges/examples.py` (renewal and LSZ roots) | `curve/check_count.py` (cylinder counts), `edges/monotone.py` |
| Theorem A | `curve/t1_lower.py` | `curve/check_count2.py` |
| Theorem B | `curve/t2_upper.py`, `curve/t2_parry.py` | `curve/check_count2.py` |
| Theorem C | `curve/t3_plateaus.py` | `curve/check_count.py` (value on a plateau) |
| Theorem D | `curve/t4_why_phi.py` (symbolic) | `curve/t4_why_phi.py` (direct simulation of discounted sums, bisection) |
| Edge reduction, universal window | `edges/check_reduction.py`, `edges/check_universal.py` | `edges/check_misc.py` (Proposition 5 recovered) |
| Dilemma windows, monotonicity | `edges/examples.py` (closed forms) | `edges/edges.py` (exhaustive search), `edges/monotone.py` |
| Theorem E (conditional) | `curve/t5_hole0.py` | `curve/t5_jump.py` |
| Identity for lexicographic shifts | `symbolic/check1_series.py` | `symbolic-referee/bf.py` (separately written brute force) |
| Corollary and the β-rational fix | `symbolic-referee/cases.py` | `symbolic-referee/theta.py`, `symbolic-referee/empty.py` |
| Trinity-Infinity claims checked | `trinity/s2_claims.py` | `trinity/s1_s3_claims.py` |
| Equilibrium set on the face, payoff-gap bound | `trinity/face_check.py` | `trinity/run_diff_check.py` (outer approximation by the self-generation operator) |
| Never-sustainable payoffs | `trinity/run_aps_test.py` | `trinity/run_aps_face1.py` |
| The whole set for δ ≤ 1/√2 | `trinity/run_p23_exact.py`, `trinity/run_p23_infeas.py` (exact rational certificate) | `trinity/run_p23_scan.py`, `trinity/run_p23_gen.py`, `trinity/run_p23_facets.py` |
| Switching of the operator | `trinity/jsr_check.py` | `trinity/jsr_cycle.py` |
| Rotation thresholds for many players | `trinity/rot_asym.py` (200 digits) | `trinity/rot_asym.py` (direct sums of payoffs) |

## How the literature was read

The literature check was made on 2026-11-18.
The literature section of the paper separates what was read in full, what was read as an abstract only, and what is recalled.
The full texts of Berg–Kitti and of Mailath–Obara–Sekiguchi were not read.
For the second paper, its own literature section says how each source was read.
The proof of Corollary 7.2 in the paper above names Raith's 1989 paper as the source of Lemma 6.2 of Allaart and Kong.
Allaart and Kong cite Raith's 1994 paper.
The second paper's literature section and `continuity/REFEREE.md` record this discrepancy.

## Use of a language model

Claude Code (Anthropic) was used to search and read the literature, to draft and check the proofs, to write the verification scripts and to draft the text.
The author is responsible for the content.
Claude is not an author.
On 2026-12-12, at the owner's request, Muse (Meta) restyled the top of the README.
The files received do not record which tool wrote the Lean code in `lean/`.
The owner says it was probably Muse (Meta).
This has not been confirmed.
The work of adding `lean/` to this repository (the build, the audit and the corrections of the comments) was done with Claude Code.

## Error reports and personal data

Errors are received through the issue form "Report an error".
From 2026-12-01, such an issue is checked by the checked intake.
The script and the workflow of the intake (`.github/checked-intake/verify.js`, `.github/workflows/checked-intake.yml`) are word-for-word copies of those in the operator's other repositories.
How personal data received in an issue is handled, and how to ask for its disclosure, correction, a stop of its use or its erasure, are in the section "Information" of the operator's [Disclaimer](https://github.com/cpsbvbng26-dotcom/cpsbvbng26-dotcom/blob/main/DISCLAIMER.en.md).
That section also applies to this repository.
From 2026-11-30, the title and text of an issue are given to no language model.
How they are handled is in the section "Issues and the language model" of the same Disclaimer.

`SECURITY.md` is also a word-for-word copy of the one in the operator's other repositories.
The "disclaimer" it names is the Disclaimer above.
Its "checked on 2026-11-12" is the day of the check in the repository it was copied from.
This repository was created on 2026-11-18.
On 2026-11-19, GitHub's API showed that private vulnerability reporting is not enabled for this repository either.

## Licence

The paper and the prose are CC BY 4.0 (`LICENSE`); the scripts, the checks and the Lean code in `lean/` are MIT (`LICENSE-CODE`).
Passages by other authors that the papers quote (statements of theorems, lemmas, remarks and the like) are not licensed under CC BY 4.0 or the MIT License and remain their owners'.
