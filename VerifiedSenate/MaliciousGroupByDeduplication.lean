import Mathlib.Data.Int.Basic

namespace VerifiedSenate.MaliciousGroupByDeduplication

/-- Equal endpoints of a monotone key stream pin every index in between.
A Senate one-pass `GROUP BY` therefore emits each key as one contiguous run. -/
theorem sorted_equal_endpoints_pin_entire_interval (arr : ℕ → ℤ)
    (hMono : ∀ {a b : ℕ}, a ≤ b → arr a ≤ arr b) {i j k : ℕ}
    (heq : arr i = arr k) (h : i ≤ j ∧ j ≤ k) : arr j = arr i := by
  have h1 := hMono h.1
  have h2 := hMono h.2
  omega

/-- Once the key strictly increases, the closed group key never returns. -/
theorem boundary_change_never_reappears_later (arr : ℕ → ℤ)
    (hMono : ∀ {a b : ℕ}, a ≤ b → arr a ≤ arr b) {i k : ℕ}
    (hlt : arr i < arr (i + 1)) (hle : i + 1 ≤ k) : arr i < arr k :=
  Int.lt_of_lt_of_le hlt (hMono hle)

/-- A strict key increase is exactly the streaming new-group flag. -/
theorem new_group_flag_triggers_on_strict_increase (arr : ℕ → ℤ) (i : ℕ) :
    arr i < arr (i + 1) → decide (arr (i + 1) ≠ arr i) = true := by
  intro h
  simp
  omega

/-- Same-key steps fold the value into the running group sum. -/
theorem same_group_accumulates_running_sum (acc v : ℤ) :
    let stepAcc (sameKey : Bool) (acc v : ℤ) := if sameKey then acc + v else v
    stepAcc true acc v = acc + v :=
  rfl

/-- A group boundary discards the previous accumulator and starts at `v`. -/
theorem group_boundary_resets_running_sum (acc v : ℤ) :
    let stepAcc (sameKey : Bool) (acc v : ℤ) := if sameKey then acc + v else v
    stepAcc false acc v = v :=
  rfl

end VerifiedSenate.MaliciousGroupByDeduplication
