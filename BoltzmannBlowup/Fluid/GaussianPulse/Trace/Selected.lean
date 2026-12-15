module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Loss
public import BoltzmannBlowup.Fluid.GaussianPulse.Continuation.Families

/-!
# Matching the actual Gaussian choices to their time laws

The cutoff retained with `eq:datum` already carries the domination
required in `eq:pulse`. Consequently the moment conclusions hold
at each selected scale without increasing the cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

open Parabolic

variable {T ε : ℝ} {P : Packets} {b : Bool} {n N : ℕ} {u w : Field}
    {ψ : Vel → ℝ} {R : ℝ → Gas} {F : Gas} {a δ : ℝ}

/-- Pointwise domination at the actual chosen cutoff yields the
controls needed for the complete central moment estimates. -/
theorem controls (h : Active T P b N) : Tail.Controls P (exponent b) N := by
  refine ⟨h.valid,?_⟩
  intro m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rintro ⟨y,z⟩
  have hp := positivePart_nonneg (exponent b) (N+j) (y,z)
  have hg : 0 ≤ gaussian (N+j) y := (Real.exp_pos _).le
  have ha := abs_le.mp (h.domination j y z)
  have hl := mul_le_mul_of_nonneg_left ha.1 hg
  have hu := mul_le_mul_of_nonneg_left ha.2 hg
  simp only [profile,positivePart,signedPart] at hp ⊢
  constructor <;> linarith only [hl,hu,hp]

/-- Every selected singular solution inherits the rates with the
exact thermal amplitude and packet cutoff from the stored datum. -/
theorem selected (hε : 0 < ε) (hT : 0 < T) (hs : AtScale ε T u w ψ P n R)
    (hr : Realization ε T (U T n) (S T n) (accuracy n) (rescaled u n) w b F)
    (hd : SelectedDatum ε T u ψ P n R b F a δ N) :
    Rates T b (series ε T P (exponent b) N) F := by
  obtain ⟨_,B,c,hB,hc,hf,hl⟩ := hr.extended
  obtain ⟨θ,_,hθ,_,_,_,_,hp⟩ := hs.preparation
  refine rates (controls hd.truncations.1) hε hT (U_gt hT n).le
    hs.background.toRegularFamily hd.parameter hB.le hf ?_ ?_
  · intro t ht x v
    exact (mul_pos hc (thermalTail_pos c v)).trans_le (hl t ht x v)
  · intro x v
    rw [hd.initial,hp.initial_eq a hd.parameter,hθ]

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
