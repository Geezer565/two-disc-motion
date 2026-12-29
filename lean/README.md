# Lean proofs for the two-disc paper

[Paper](../paper/disc-laws.pdf) · [Verification log](../verification/lean.txt) · [Repository overview](../README.md)

Each module imports Std. The statements below make the assumptions supplied by the written proof explicit. Line links refer to the definitions and theorems in this version.

## Ordered crossings and forced directions

[Balance.lean](Balance.lean#L57) proves a telescoping identity for a finite list of legs. Given valid leg data and cancellation at the endpoints, [control](Balance.lean#L98) bounds individual terms by the total gap. The construction of ordered crossing times and the geometric signs in Section 3 are proved in the paper.

[Locks.lean](Locks.lean#L67) starts from an ordered clock with a countable dense set and a separation property for occurrences of distinct directions. It proves that directions occurring at multiple times form a countable set. [command_factors](Locks.lean#L79) gives a command as a function of direction outside countably many exceptions. Section 4 establishes the separation property on a common full-measure set and supplies the measurable disintegration argument.

## Allocation and timing

[Fan.lean](Fan.lean#L606) treats finite allocation data with an arbitrary number of joint coordinates. The synthesis step assumes that the projected path is safe. [retime](Fan.lean#L706) assumes that the monotone clock covers the time interval and proves the endpoint identities and convex bounds for finite partitions. Section 5 handles continuous distributions, absolute continuity of the clock and the measurable execution on slack intervals.

## One cut

[Cut.lean](Cut.lean#L454) proves `one_cut_schedule`. Given the ordered list, sign conditions and feasible allocation, it constructs a split, preserves all additive readings and bounds the resulting list length by the two input lengths plus one. Section 8 establishes those hypotheses from a planar placement and checks collision avoidance on every segment. The sharp lower-bound examples are proved in the paper.

## Replay

With Lean 4.12.0 and Python 3.10 or later, run from the repository root.

~~~sh
python -X utf8 -B lean/verify.py
~~~

Use `--lean /path/to/lean` to select a specific executable. [verify.py](verify.py) compiles in a temporary directory, prints SHA-256 digests, checks named theorem dependencies and runs [ReplayProject.lean](ReplayProject.lean) against a fresh Std environment. The log distinguishes the 129 named theorem audits from the 402 replayed declarations, which include generated declarations.
