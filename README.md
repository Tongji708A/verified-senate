# Verified Senate Maliciously-Secure Collaborative SQL Analytics in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-senate/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-senate/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Senate: A Maliciously-Secure Collaborative Analytics Platform* by Rishabh Poddar, Sukrit Kalra, Avishay Yanai, Ryan Deng, Raluca Ada Popa, and Joseph M. Hellerstein (30th USENIX Security Symposium 2021, pp. 2129–2146 / [IACR ePrint 2021/1076](https://eprint.iacr.org/2021/1076)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Senate** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **`O(N)` Sortedness Verification vs. `O(N log^2 N)` MPC Sort (`VerifiableSortedInputCheck.lean`)**: Proves by induction that `N - 1` adjacent checks `∀ i, arr i ≤ arr (i + 1)` imply global pairwise sortedness `∀ i ≤ j, arr i ≤ arr j` (`Monotone arr`), cutting `N - 1 < N * logSq` MPC gates dramatically!
- **Authenticated Subcircuit Stitching (`DecomposedSubcircuitStitch.lean`)**: Proves that binding output wire commitment `C(w)` of `Subcircuit 1` to input wire commitment `C(w')` of `Subcircuit 2` enforces `w = w'` against malicious parties trying to swap intermediate SQL tables!
- **Linear Sorted-Run `GROUP BY` (`MaliciousGroupByDeduplication.lean`)**: Proves that under `StrictMono` / `Monotone` keys, equal keys form a single contiguous interval (`arr i = arr k ∧ i ≤ j ≤ k → arr j = arr i`)!
- **Unsorted-Input Split-Group Attack & Strict-Order Guard (`SenateSoundnessExtractor.lean`)**: Exhibits how in semi-honest MPC, assuming a party pre-sorted its local table lets a **malicious** party feed `[10, 20, 10]` so `1`-pass adjacent `GROUP BY` outputs **two** separate groups for key `10` (bypassing `HAVING SUM < limit`!), and proves `arr 0 ≤ arr 1 ≤ arr 2` rejects `[10, 20, 10]` (`20 ≤ 10` is `false`)!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Replacing `O(N log^2 N)` in-MPC bitonic sorting with `O(N)` adjacent comparison check `x_0 ≤ x_1 ≤ ... ≤ x_{n-1}` over party-locally sorted inputs! | `adjacent_le_implies_global_monotone`, `adjacent_le_ordered_pair`, `adjacent_strict_lt_implies_strict_order`, `adjacent_strict_lt_banishes_duplicates`, `linear_check_beats_bitonic_mpc_sort` | [`VerifiableSortedInputCheck.lean`](VerifiedSenate/VerifiableSortedInputCheck.lean) |
| Senate's MPC decomposition: chaining small `k`-party subcircuits via committed wire digests `(c_out == c_in_next)` instead of one monolithic `m`-party circuit | `injective_commitment_stitch_forces_wire_equality`, `three_stage_pipeline_end_to_end_fidelity`, `two_party_subcircuit_smaller_than_m_party_mpc`, `concrete_16_party_decomposition_saving`, `mismatched_intermediate_table_rejected` | [`DecomposedSubcircuitStitch.lean`](VerifiedSenate/DecomposedSubcircuitStitch.lean) |
| Sorted-run boundary indicator `isNewGroup(i) := (k_i ≠ k_{i-1})` computing maliciously-secure `GROUP BY` / `INTERSECT` in `1` linear pass | `sorted_equal_endpoints_pin_entire_interval`, `boundary_change_never_reappears_later`, `new_group_flag_triggers_on_strict_increase`, `same_group_accumulates_running_sum`, `group_boundary_resets_running_sum` | [`MaliciousGroupByDeduplication.lean`](VerifiedSenate/MaliciousGroupByDeduplication.lean) |
| Malicious party feeding **unsorted** or **duplicate** inputs to corrupt `1`-pass set-intersection / `GROUP BY` (`[2, 1, 2]` splits group `2` into two fake groups!) vs. `O(N)` strict-order rejection | `unsorted_input_splits_group_to_evade_having_threshold`, `senate_adjacent_order_check_rejects_7_8_7_split`, `duplicate_keys_in_non_strict_list_double_count_intersect`, `swapping_subcircuit_wire_without_commitment_corrupts_output`, `commitment_check_blocks_the_swap` | [`SenateSoundnessExtractor.lean`](VerifiedSenate/SenateSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Malicious Party Bypassing `HAVING SUM(amount) ≤ Threshold` By Splitting Equal Keys Across Unsorted Positions ([`SenateSoundnessExtractor.lean`](VerifiedSenate/SenateSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Fast MPC analytics ask each bank to pre-sort its own rows locally by `customer_id` before running a linear `O(N)` streaming `GROUP BY`; a malicious bank submitting `[(id=7, 6000), (id=8, 100), (id=7, 6000)]` splits `id=7`'s `$12,000` into two `$6,000 < $10,000` sub-runs that evade AML threshold alerts unless the MPC circuit checks `id_i ≤ id_{i+1}`!
   - **Our Solution**: We construct this exact split-run threshold-evasion counterexample and prove via `Monotone` interval convexity (`arr i = arr k ∧ i ≤ j ≤ k → arr j = arr i`) that `O(N)` adjacent `≤` checks make split runs mathematically impossible!
2. **Duplicate Local Keys Inflating Multi-Party Set Intersection `A ∩ B` ([`VerifiableSortedInputCheck.lean`](VerifiedSenate/VerifiableSortedInputCheck.lean))**:
   - **Open Problem During Verification**: Non-strict `x_i ≤ x_{i+1}` still permits `[7, 7]` to match twice in `INTERSECT`!
   - **Our Solution**: We prove strict `x_i < x_{i+1}` implies `StrictMono` (`Function.Injective`), banning duplicate inputs in `O(N)`!

## Scope

This repository mechanizes `O(N)` adjacent sortedness/uniqueness MPC checks, committed subcircuit stitching, contiguous `GROUP BY` interval convexity, and unsorted split-run evasion defenses of Senate.

## Axiom Audit

[`VerifiedSenate/Audit/Axioms.lean`](VerifiedSenate/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSenate/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_senate,
  author       = {Xu, Hao},
  title        = {{Verified Senate}: A {Lean~4} Formalization of Malicious-MPC Query Decomposition, Verifiable Local Input-Sorting Circuits, Authenticated Intermediate Digest Chaining, and Unsorted-Input Equivocation Attacks},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-senate}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Senate: A Maliciously-Secure Collaborative Analytics Platform* by Rishabh Poddar, Sukrit Kalra, Avishay Yanai, Ryan Deng, Raluca Ada Popa, and Joseph M. Hellerstein (30th USENIX Security Symposium 2021, pp. 2129–2146 / [IACR ePrint 2021/1076](https://eprint.iacr.org/2021/1076)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
