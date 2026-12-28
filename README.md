# Exact velocity distributions for two discs avoiding collision

[Xiaobing Ma](https://orcid.org/0009-0009-4551-1916), [Kezhuo Yang](https://orcid.org/0009-0008-8261-0596), and [Daoyan Chen](mailto:2024312149@stu.hit.edu.cn)

South China University of Technology · Shanghai Jiao Tong University · Harbin Institute of Technology, Shenzhen

[Preprint (PDF)](paper/disc-laws.pdf) · [LaTeX source](paper/disc-laws.tex) · [Two-disc exchange (HTML, Chinese)](examples/exchange.html)

Suppose a controller records the time spent at each pair of velocities but loses the order. Can the two discs still reach their destinations without overlapping?

For a feasible finite menu of **N** commands, sorting the relative velocities in circular order and splitting at most one command suffices. For three commands the split can be unique. Download the [interactive example](examples/exchange.html) and open it locally to vary the split. Giving the horizontal command a quarter of a second at each end keeps the discs tangent at the two closest approaches.

For a continuous menu the relative velocity distribution alone need not determine feasibility. The paper describes the additional condition at forced contacts (Theorem 2.1), explains what finitely many measurements can detect (Section 6), and classifies planar convex exclusions for which averaging is always removable (Theorem 7.2).

## Reproducing the checks

From the repository root, use Python 3.10 or later and Lean 4.12.0 on PATH. No Mathlib installation is required.

~~~sh
python -B examples/check_schedule.py
python -X utf8 -B lean/verify.py
~~~

The first script checks 2,000 finite examples using floating-point geometry. It includes an independent search over continuous cut positions on 1,081 inputs. The second builds the Lean modules in a fresh directory, inspects their axioms and replays their declarations. Pass the Lean executable with the --lean option if needed.

| Module | Scope |
|---|---|
| [Fan](lean/Fan.lean) | Allocation, time and projected displacement identities |
| [Cut](lean/Cut.lean) | Ordered allocation and run count given the geometric prefix constraints |
| [Balance](lean/Balance.lean) | Algebra of the crossing identity and bounds on its defects |
| [Locks](lean/Locks.lean) | Countability of repeated directions given temporal separation |

[Lean verification log](verification/lean.txt) · [Numerical checks](verification/schedules.txt)

The manuscript contains the geometric and measure-theoretic proofs. Only the listed parts have been formalized. The paper builds with pdfLaTeX from the single TeX file. Run it three times for the cross-references.

## Provenance

OpenAI Codex contributed to the mathematical development, manuscript, literature search, verification code and examples under human direction. This repository accompanies a preprint.
