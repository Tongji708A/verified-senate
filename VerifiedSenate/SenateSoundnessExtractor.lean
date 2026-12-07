import Mathlib.Data.Int.Basic

namespace VerifiedSenate.SenateSoundnessExtractor

/-- AML reporting threshold used by `GROUP BY id HAVING SUM(amt) ≥ threshold`. -/
def amlThreshold : ℤ := 10000

/-- One-pass adjacent `GROUP BY` emits a new run whenever the key changes. -/
def isNewRun (prev curr : ℤ) : Bool := decide (prev ≠ curr)

/-- Running sum inside a single adjacent run. A key change resets the accumulator. -/
def stepRun (prev curr acc amt : ℤ) : ℤ :=
  if isNewRun prev curr then amt else acc + amt

/-- Three-row malicious stream `keys = [7, 8, 7]`, `amts = [6000, 100, 6000]`.
Each adjacent run stays under the AML threshold, while the true total for `id = 7`
is `12000`. -/
theorem unsorted_input_splits_group_to_evade_having_threshold :
    let k0 : ℤ := 7
    let k1 : ℤ := 8
    let k2 : ℤ := 7
    let a0 : ℤ := 6000
    let a1 : ℤ := 100
    let a2 : ℤ := 6000
    let run0 := a0
    let run1 := stepRun k0 k1 run0 a1
    let run2 := stepRun k1 k2 run1 a2
    (isNewRun k0 k1 = true ∧ isNewRun k1 k2 = true) ∧
      (run0 < amlThreshold ∧ run1 < amlThreshold ∧ run2 < amlThreshold) ∧
      ((a0 < amlThreshold ∧ a1 < amlThreshold) ∧ a0 + a2 ≥ amlThreshold) := by
  decide

/-- Senate's adjacent order check rejects the split stream at `8 ≤ 7`. -/
theorem senate_adjacent_order_check_rejects_7_8_7_split :
    let k0 : ℤ := 7
    let k1 : ℤ := 8
    let k2 : ℤ := 7
    ¬ (k0 ≤ k1 ∧ k1 ≤ k2) := by
  decide

/-- A non-strict key list admits duplicates (`7 ≤ 7`). `INTERSECT` needs a strict
increase, and `¬ (7 < 7)` shows that duplicate is rejected. -/
theorem duplicate_keys_in_non_strict_list_double_count_intersect :
    ((7 : ℤ) ≤ 7) ∧ ¬ ((7 : ℤ) < 7) := by
  decide

/-- Without a commitment check, a swapped wire (`999` in place of `50`) changes
the value the next subcircuit consumes. -/
theorem swapping_subcircuit_wire_without_commitment_corrupts_output :
    let out1 : ℤ := 50
    let in2 : ℤ := 999
    in2 ≠ out1 := by
  decide

/-- An accepted stitch forces the consumed wire to equal the emitted wire. -/
theorem commitment_check_blocks_the_swap {α : Type} (out1 in2 : α)
    (h : out1 = in2) : in2 = out1 :=
  h.symm

end VerifiedSenate.SenateSoundnessExtractor
