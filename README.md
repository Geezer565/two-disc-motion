# Exact velocity distributions for two discs avoiding collision

[Xiaobing Ma](https://orcid.org/0009-0009-4551-1916) · [Kezhuo Yang](https://orcid.org/0009-0008-8261-0596) · [Daoyan Chen](mailto:2024312149@stu.hit.edu.cn)

South China University of Technology · Shanghai Jiao Tong University · Harbin Institute of Technology, Shenzhen

[Read the paper](paper/disc-laws.pdf) · [Lean proofs](lean/) · [Verification logs](verification/) · [Examples](examples/)

A controller recorded how long two discs spent at each pair of velocities but lost the order. Can the commands be rearranged to reach the same destinations without a collision?

## Paper

[Preprint (PDF, 17 pages)](paper/disc-laws.pdf) · [Self-contained LaTeX source](paper/disc-laws.tex)

For a finite menu of $N$ commands, a feasible averaged motion can be replaced by a schedule that uses every command for its prescribed duration. Sorting the relative velocities in circular order and splitting at most one command suffices. For $N \ge 3$, some instances require $N+1$ constant runs.

For continuous distributions, two commands can share a relative direction and differ in their joint velocities. At certain forced contacts that distinction decides whether the distribution can be executed exactly.

| Question | Where to look |
|---|---|
| When is the entire joint velocity distribution realizable? | Theorem 2.1, Sections 3–5 |
| What can finitely many velocity measurements detect? | Section 6 |
| Which planar convex obstacles always allow averaging to be removed? | Theorem 7.2 |
| How many constant runs are necessary and sufficient for two discs? | Theorem 8.1 |

To build the PDF, run `pdflatex disc-laws.tex` three times in [paper/](paper/).

## Lean proofs

[Proof guide](lean/README.md) · [Verification script](lean/verify.py)

| File | Formalized step | Named theorems |
|---|---|---:|
| [Balance.lean](lean/Balance.lean) | Crossing identity and bounds on the nonnegative terms | 9 |
| [Locks.lean](lean/Locks.lean) | Countability of repeated directions under temporal separation | 6 |
| [Fan.lean](lean/Fan.lean) | Finite allocations, projected displacement and changes of clock | 71 |
| [Cut.lean](lean/Cut.lean) | Ordered allocation and run count under the geometric prefix constraints | 43 |

The formalization covers selected steps. The paper supplies the planar geometry, the measure-theoretic arguments and the proofs connecting these steps.

## Verification logs

[Lean replay and axiom audit](verification/lean.txt) · [Numerical checks](verification/schedules.txt)

Run from the repository root with Python 3.10 or later and Lean 4.12.0 on your path. The proofs use Std only.

~~~sh
python -X utf8 -B lean/verify.py --summary
python -B examples/check_schedule.py
~~~

The replay checks 129 named theorems and replays 402 safe declarations with no skipped entries. Omit `--summary` to print the statements and their axiom dependencies. The numerical checks cover 2,000 inputs, including an independent search over cut positions on 1,081 of them.

## Examples

[Interactive exchange (HTML, Chinese)](examples/exchange.html) · [Schedule checker (Python)](examples/check_schedule.py)

Download the HTML file and open it locally. In the three-command exchange of Section 8, the horizontal command lasts half a second. Try assigning a quarter of a second to each end, then move the split slightly. Only the equal split keeps both diagonal segments clear of the open disc.

## Research record

OpenAI Codex assisted with the mathematical development, writing, literature search, verification code and examples under human direction.
