module

public import BoltzmannBlowup.Fluid.LogLimit.Comparison
public import BoltzmannBlowup.Fluid.Global.Continuous

/-!
# Logarithmic comparison on a single free flight

Remark 4, `sec:conclude`. We exploit the favourable ordering of the
two normalised losses and also use the sum of the absolute normalised
collision terms. Their minimum provides control uniformly over the
whole time interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global

namespace LogLimit

variable {ε a b U t : ℝ} {f g : Vel → Vel → ℝ} {F G : Gas}

/-- The comparison cost is symmetric. -/
theorem cost_swap (a b : ℝ) (u w : Vel → ℝ) (v : Vel) :
    cost b a w u v = cost a b u w v := by
  rw [cost,cost,add_comm (logCost b w v),abs_sub_comm,abs_sub_comm
    (Capped.factor b (mass w) * mass w)]

/-- The derivative of the logarithm with respect to the fast clock. -/
def rate (a : ℝ) (u : Vel → ℝ) (v : Vel) :=
  Capped.factor a (mass u) * Q u u v / (1+u v)

/-- The logarithmic derivative written using the two coefficients. -/
theorem rate_eq (a : ℝ) (u : Vel → ℝ) (v : Vel) :
    rate a u v = value (Capped.factor a (mass u) * Qplus u u v)
      (Capped.factor a (mass u) * mass u) (u v) := by
  rw [rate,Mild.Q_self,value]
  ring

/-- Absolute value of the logarithmic derivative. -/
theorem abs_rate {u : Vel → ℝ} (hu : ∀ w, 0 ≤ u w) (a : ℝ) (v : Vel) :
    |rate a u v| = logCost a u v := by
  rw [rate,abs_div,abs_of_nonneg (add_nonneg zero_le_one (hu _))]
  rfl

/-- At the larger density the one-sided derivative is bounded by
the minimum of the absolute and coefficient costs. -/
theorem rate_le {u w : Vel → ℝ} (ha : 0 < a) (hu : ∀ p, 0 ≤ u p)
    (hw : ∀ p, 0 ≤ w p) (v : Vel) (h : w v ≤ u v) :
    rate a u v - rate b w v ≤ cost a b u w v := by
  refine le_min ?_ ?_
  · rw [← abs_rate hu,← abs_rate hw]
    exact (le_abs_self _).trans (abs_sub ..)
  · have hm : 0 ≤ mass u := integral_nonneg hu
    have hq : 0 ≤ Qplus u u v := integral_nonneg fun _ => mul_nonneg (hu _) (hu _)
    have hk := (Capped.factor_pos ha hm).le
    rw [rate_eq,rate_eq]
    exact value_le (mul_nonneg hk hq) (mul_nonneg hk hm) (hw v) h _ _

/-- Logarithm of the density read in characteristic coordinates. -/
def trajectory (ε : ℝ) (F : Gas) (z : Phase) (s : ℝ) :=
  Real.log (1+F s (freeX ε s z.1 z.2) z.2)

/-- Comparison integral along the whole segment of a free trajectory. -/
def charge (ε U a b : ℝ) (F G : Gas) (z : Phase) :=
  (ε^2)⁻¹ * ∫ s in Icc 0 U,
    cost a b (F s (freeX ε s z.1 z.2)) (G s (freeX ε s z.1 z.2)) z.2

/-- Derivative of the logarithmic trajectory on a closed interval. -/
theorem trajectory_deriv (h : Capped.Solution ε a f F) (z : Phase) (ht : t ∈ Icc 0 U) :
    HasDerivWithinAt (trajectory ε F z)
      ((ε^2)⁻¹ * rate a (F t (freeX ε t z.1 z.2)) z.2) (Icc 0 U) t := by
  have hd := (h.flow t ht.1 z.1 z.2).mono (show Icc 0 U ⊆ Ici 0 from Icc_subset_Ici_self)
  convert (hd.const_add 1).log (add_pos zero_lt_one (h.positive _ ht.1 _ _)).ne' using 1
  · rfl
  simp only [Capped.source,rho,rate]
  ring

/-- One-sided stability when the two initial values agree. -/
theorem compare (h : Capped.Solution ε a f F) (k : Capped.Solution ε b g G)
    (z : Phase) (he : F 0 z.1 z.2 = G 0 z.1 z.2) (ht : t ∈ Icc 0 U) :
    trajectory ε F z t - trajectory ε G z t ≤ charge ε U a b F G z := by
  have hc := ((cost_joint h k).mono (show Icc 0 U ⊆ Ici 0
    from Icc_subset_Ici_self)).line ε z.1 z.2
  rw [charge,← integral_const_mul]
  refine barrier (u := trajectory ε F z - trajectory ε G z) ?_
    (fun _ hs => (trajectory_deriv h z hs).sub (trajectory_deriv k z hs))
    (hc.const_mul _) ?_ ?_ ht
  · simp only [Pi.sub_apply,trajectory,Mild.freeX_zero,he,sub_self,le_rfl]
  · intro s hs
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (cost_nonneg (fun _ => (h.positive s hs.1 _ _).le)
        (fun _ => (k.positive s hs.1 _ _).le) ..)
  · intro s hs hh
    have h₁ := h.positive s hs.1 (freeX ε s z.1 z.2)
    have h₂ := k.positive s hs.1 (freeX ε s z.1 z.2)
    rw [Pi.sub_apply,trajectory,trajectory,sub_nonneg,
      Real.log_le_log_iff (add_pos zero_lt_one (h₂ _)) (add_pos zero_lt_one (h₁ _)),
      add_le_add_iff_left] at hh
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (rate_le h.cap (fun _ => (h₁ _).le)
      (fun _ => (h₂ _).le) z.2 hh) (inv_nonneg.mpr (sq_nonneg _))

/-- The absolute logarithmic difference is bounded uniformly in time by
one and the same integral along the trajectory. -/
theorem compare_abs (h : Capped.Solution ε a f F) (k : Capped.Solution ε b g G)
    (z : Phase) (he : F 0 z.1 z.2 = G 0 z.1 z.2) (ht : t ∈ Icc 0 U) :
    |trajectory ε F z t - trajectory ε G z t| ≤ charge ε U a b F G z := by
  have hh := compare k h z he.symm ht
  rw [charge] at hh
  simp only [cost_swap a b] at hh
  exact abs_le.mpr ⟨by rw [neg_le,neg_sub]; exact hh,compare h k z he ht⟩

end LogLimit
end BoltzmannBlowup.Fluid.Global
