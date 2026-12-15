module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Reflection
public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Selected

/-!
# Central moment laws on the mild continuation

Use the literal longer interval of Remark 3 (`sec:conclude`).
The gain estimate applies with the time distance measured from either
side of T, and the initial Gaussian series still gives the same lower
bound along flights.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {T ε U B a : ℝ} {G : ℝ → Gas} {F : Gas} {S : Packets} {b : Bool} {N : ℕ}

private theorem reflected_time (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 (U-T)) :
    T + (U-T-t) ∈ Icc 0 U :=
  ⟨hT.le.trans (le_add_of_nonneg_right (sub_nonneg.mpr ht.2)),by linarith only [ht.1]⟩

private theorem reflected_comparison (hN : Tail.Controls S (exponent b) N)
    (hε : 0 < ε) (hT : 0 < T) (h : Comparison U (series ε T S (exponent b) N) F) :
    Comparison (U-T) (series ε (U-T) S (exponent b) N) (backward T (U-T) F) := by
  constructor
  · obtain ⟨c,hc,hl⟩ := h.lower
    refine ⟨c/4,by positivity,fun s hs v => ?_⟩
    have hx := (reflected hN hε T (U-T) s v).2
    have hh := mul_le_mul_of_nonneg_left hx hc.le
    refine le_trans ?_ (hl _ (reflected_time hT hs) v)
    unfold backward at hh
    linarith only [hh]
  · obtain ⟨A,hA,K,hK,hu⟩ := h.upper
    refine ⟨A*4,by positivity,K,hK,fun s hs v => ?_⟩
    refine (hu _ (reflected_time hT hs) v).trans (add_le_add_right ?_ _)
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left (reflected hN hε T (U-T) s v).1 hA.le

/-- The solution on the longer interval obeys the same central estimates
when read backward toward T. The new remaining time is physical time minus T. -/
theorem rates_after (hN : Tail.Controls S (exponent b) N) (hε : 0 < ε) (hT : 0 < T)
    (hU : T < U) (hu : U ≤ T+1) (hG : Regular.RegularFamily ε U G)
    (ha : a ∈ Regular.parameters ε) (hB : 0 ≤ B) (hf : Mild.Solution ε T U B F)
    (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v)
    (hi : Mild.Initial ε T (G a) (series ε T S (exponent b) N) F) :
    Rates (U-T) b (series ε (U-T) S (exponent b) N) (backward T (U-T) F) := by
  have h := compare_on hε hT hU.le le_rfl hu hG ha hB hf hp (series_free _ _ _ _ _) hi
  refine rates_of_comparison hN hε (sub_pos.mpr hU) le_rfl
    (reflected_comparison hN hε hT h) ?_ (fun _ ht => hp _ (reflected_time hT ht))
  exact hf.continuous.comp (f := fun p : ℝ × Phase => (T+(U-T-p.1),p.2))
    (by fun_prop) (fun _ ht => ⟨reflected_time hT ht.1,trivial⟩)

open Parabolic

/-- On the post-focus part of the selected slab, the nonlinear gas
again obeys all the low-order rates with elapsed time as variable. -/
theorem selected_after {P : Packets} {n : ℕ} {u w : Field} {R : ℝ → Gas}
    {ψ : Vel → ℝ} {δ : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hs : AtScale ε T u w ψ P n R)
    (hr : Realization ε T (Parabolic.U T n) (Parabolic.S T n)
      (accuracy n) (rescaled u n) w b F)
    (hd : SelectedDatum ε T u ψ P n R b F a δ N) :
    Rates (Parabolic.U T n-T) b (series ε (Parabolic.U T n-T) P (exponent b) N)
      (backward T (Parabolic.U T n-T) F) := by
  obtain ⟨_,B,c,hB,hc,hf,hl⟩ := hr.extended
  obtain ⟨θ,_,hθ,_,_,_,_,hp⟩ := hs.preparation
  refine rates_after (controls hd.truncations.1) hε hT (U_gt hT n) (U_le T n)
    hs.background.toRegularFamily hd.parameter hB.le hf ?_ ?_
  · intro t ht x v
    exact (mul_pos hc (thermalTail_pos c v)).trans_le (hl t ht x v)
  · intro x v
    rw [hd.initial,hp.initial_eq a hd.parameter,hθ]

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
