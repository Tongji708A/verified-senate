import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedSenate.DecomposedSubcircuitStitch

/-- Authenticated wire handoff: subcircuit 2 accepts the incoming wire iff the
commitment matches the commitment emitted by subcircuit 1. -/
def stitchAccept {α β : Type} (commit : α → β) (outVal inVal : α) : Prop :=
  commit outVal = commit inVal

theorem injective_commitment_stitch_forces_wire_equality
    {α β : Type} {commit : α → β} {out1 in2 : α}
    (hInj : Function.Injective commit) (h : commit out1 = commit in2) :
    out1 = in2 :=
  hInj h

theorem three_stage_pipeline_end_to_end_fidelity
    {α β γ : Type} {C : α → β} {f1 : γ → α} {f2 : α → α}
    {x : γ} {out1 in2 out2 in3 : α}
    (hInj : Function.Injective C)
    (hOut1 : out1 = f1 x) (hStitch12 : C out1 = C in2)
    (hOut2 : out2 = f2 in2) (hStitch23 : C out2 = C in3) :
    in3 = f2 (f1 x) := by
  have hWire12 : out1 = in2 := hInj hStitch12
  have hWire23 : out2 = in3 := hInj hStitch23
  rw [← hWire23, hOut2, ← hWire12, hOut1]

/-- Pairwise authenticated-garbling cost is `O(k^2)`. A 16-party query decomposed
into 2-party subcircuits shrinks that quadratic factor by `64×`. -/
theorem two_party_subcircuit_smaller_than_m_party_mpc
    (m gates : ℕ) (hlt : 2 < m) (hm : m = 16) (hg : 1 ≤ gates) :
    2 * 2 * gates < m * m * gates := by
  have hSixteen : (2 : ℕ) < 16 := by
    rw [hm] at hlt
    exact hlt
  rw [hm]
  nlinarith [hSixteen, hg]

theorem concrete_16_party_decomposition_saving :
    (2 * 2) * 1000 < (16 * 16) * 1000 := by
  decide

theorem mismatched_intermediate_table_rejected
    {α : Type} [DecidableEq α] {c1 c2 : α} (h : c1 ≠ c2) :
    decide (c1 = c2) = false := by
  simp [h]

end VerifiedSenate.DecomposedSubcircuitStitch
