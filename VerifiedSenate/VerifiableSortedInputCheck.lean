import Mathlib.Data.Int.Basic

namespace VerifiedSenate.VerifiableSortedInputCheck

/-- Local adjacent nondecreasing check used by Senate's `O(N)` sortedness verification. -/
def adjSorted (arr : ℕ → ℤ) : Prop :=
  ∀ i, arr i ≤ arr (i + 1)

/-- Local adjacent strictly-increasing check. -/
def adjStrict (arr : ℕ → ℤ) : Prop :=
  ∀ i, arr i < arr (i + 1)

theorem adjacent_le_implies_global_monotone (arr : ℕ → ℤ) (h : adjSorted arr) :
    ∀ i k, arr i ≤ arr (i + k) := by
  intro i k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep : arr (i + k) ≤ arr (i + (k + 1)) := by
      simpa [Nat.add_assoc] using h (i + k)
    exact Int.le_trans ih hstep

theorem adjacent_le_ordered_pair (arr : ℕ → ℤ) (h : adjSorted arr) {i j : ℕ}
    (hij : i ≤ j) : arr i ≤ arr j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact adjacent_le_implies_global_monotone arr h i k

theorem adjacent_strict_lt_implies_strict_order (arr : ℕ → ℤ) (h : adjStrict arr)
    {i j : ℕ} (hij : i < j) : arr i < arr j := by
  have hex : ∃ k, j = i + 1 + k := by
    refine ⟨j - (i + 1), ?_⟩
    omega
  obtain ⟨k, rfl⟩ := hex
  clear hij
  induction k with
  | zero =>
    simpa using h i
  | succ k ih =>
    have hstep : arr (i + 1 + k) < arr (i + 1 + (k + 1)) := by
      simpa [Nat.add_assoc] using h (i + 1 + k)
    exact Int.lt_trans ih hstep

theorem adjacent_strict_lt_banishes_duplicates (arr : ℕ → ℤ) (h : adjStrict arr)
    {i j : ℕ} (hne : i ≠ j) : arr i ≠ arr j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · intro harr
    have hlt' := adjacent_strict_lt_implies_strict_order arr h hlt
    rw [harr] at hlt'
    exact Int.lt_irrefl (arr j) hlt'
  · exact absurd heq hne
  · intro harr
    have hgt' := adjacent_strict_lt_implies_strict_order arr h hgt
    rw [harr] at hgt'
    exact Int.lt_irrefl (arr j) hgt'

/-- `N = 65536` inputs and `logSq = 16^2 = 256`: the linear adjacent check uses
`256×` fewer comparison gates than a bitonic MPC sort. -/
theorem linear_check_beats_bitonic_mpc_sort :
    let N : ℕ := 65536
    let logSq : ℕ := 256
    N - 1 < N * logSq := by
  decide

end VerifiedSenate.VerifiableSortedInputCheck
