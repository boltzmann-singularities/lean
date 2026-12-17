module

public import BoltzmannSoft.Data.Average

/-!
# Weighted Gagliardo–Nirenberg inequality

Remark 2 (`rem:data`, §1.2) uses a spatial
Gagliardo–Nirenberg inequality integrated against the energy weight.
Here `Initial.weighted_gagliardo_nirenberg` proves it by optimising the
radius in `Initial.spatial_average`. All suprema are pointwise and the
right-hand side uses only the pure spatial derivative at the top order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft.Initial

/-- Membership in Cᵇʲ on phase space, including the order-zero bound. -/
def BoundedPhaseDerivatives (j : ℕ) (g : Vel × Vel → ℝ) : Prop :=
  ContDiff ℝ j g ∧ ∀ i : ℕ, i ≤ j → ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ C

/-- Spatial supremum F(v) from the initial regularity remark. -/
def spatialSup (g : Vel × Vel → ℝ) (v : Vel) : ℝ := ⨆ x : Vel, g (x, v)

/-- Uniform norm of the j-th pure spatial derivative. -/
def spatialDerivativeNorm (j : ℕ) (g : Vel × Vel → ℝ) : ℝ :=
  ⨆ z : Vel × Vel, ‖iteratedFDeriv ℝ j (fun x => g (x,z.2)) z.1‖

/-- Explicit dimension-three constant after optimising the averaging radius. -/
def gnConstant (j : ℕ) : ℝ := 2 * averageConstant j * 2 ^ (3 / (j : ℝ))

/-- The constant of the weighted Gagliardo–Nirenberg inequality is positive. -/
theorem gnConstant_pos (j : ℕ) : 0 < gnConstant j := by
  have := averageConstant_pos j
  unfold gnConstant
  positivity

variable {j : ℕ} {g : Vel × Vel → ℝ}

/-- Boundedness of the function follows from the order-zero derivative bound. -/
theorem BoundedPhaseDerivatives.bounded (hg : BoundedPhaseDerivatives j g) :
    ∃ C : ℝ, ∀ z, g z ≤ C := by
  obtain ⟨C,hC⟩ := hg.2 0 (Nat.zero_le _)
  refine ⟨C, fun z => ?_⟩
  apply (le_abs_self _).trans
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC z

private theorem BoundedPhaseDerivatives.range_bdd (hg : BoundedPhaseDerivatives j g) (v : Vel) :
    BddAbove (range fun x => g (x,v)) := by
  obtain ⟨C,hC⟩ := hg.bounded
  exact ⟨C, forall_mem_range.mpr fun x => hC _⟩

/-- The spatial supremum dominates the function for every spatial point. -/
theorem BoundedPhaseDerivatives.le_spatialSup (hg : BoundedPhaseDerivatives j g) (x v : Vel) :
    g (x,v) ≤ spatialSup g v :=
  le_ciSup (hg.range_bdd v) x

/-- The supremum is Borel measurable by lower semicontinuity. -/
theorem BoundedPhaseDerivatives.measurable_spatialSup (hg : BoundedPhaseDerivatives j g) :
    Measurable (spatialSup g) := by
  exact (lowerSemicontinuous_ciSup (f := fun x v => g (x,v)) hg.range_bdd
    fun x => (hg.1.continuous.comp (continuous_const.prodMk continuous_id)).lowerSemicontinuous).measurable

/-- Restriction to a fixed velocity slice has linear part of norm one. -/
theorem spatial_derivative_le_phase (hg : ContDiff ℝ j g) (x v : Vel) :
    ‖iteratedFDeriv ℝ j (fun y => g (y,v)) x‖ ≤ ‖iteratedFDeriv ℝ j g (x,v)‖ := by
  let A := ContinuousLinearMap.inl ℝ Vel Vel
  let G := fun z : Vel × Vel => g (z + (0,v))
  have hG : ContDiff ℝ j G := hg.comp (contDiff_id.add contDiff_const)
  have he : (fun y => g (y,v)) = G ∘ A := by
    ext y
    simp [G, A]
  rw [he, A.iteratedFDeriv_comp_right hG x le_rfl]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [G, iteratedFDeriv_comp_add_right, A, ContinuousLinearMap.norm_inl,
    Finset.prod_const_one, mul_one, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
    add_zero, zero_add, le_refl]

/-- The spatial derivative norm is a genuine upper bound on every slice. -/
theorem BoundedPhaseDerivatives.spatial_bound (hg : BoundedPhaseDerivatives j g) (v x : Vel) :
    ‖iteratedFDeriv ℝ j (fun y => g (y,v)) x‖ ≤ spatialDerivativeNorm j g := by
  obtain ⟨C,hC⟩ := hg.2 j le_rfl
  unfold spatialDerivativeNorm
  refine le_ciSup (f := fun z : Vel × Vel => ‖iteratedFDeriv ℝ j (fun y => g (y,z.2)) z.1‖)
    ⟨C, forall_mem_range.mpr fun z => ?_⟩ (x,v)
  exact (spatial_derivative_le_phase hg.1 z.1 z.2).trans (hC z)

private theorem optimize_positive (hj : 0 < j) {M F W : ℝ}
    (hM : 0 < M) (hF : 0 ≤ F) (hW : 0 ≤ W)
    (h : ∀ R : ℝ, 0 < R → F ≤ M * R ^ j + averageConstant j * W / R ^ 3) :
    F ^ (1 + 3 / (j : ℝ)) ≤ gnConstant j * M ^ (3 / (j : ℝ)) * W := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hc := gnConstant_pos j
  rcases hF.eq_or_lt with rfl | hf
  · rw [Real.zero_rpow (by positivity : (1 + 3 / (j : ℝ)) ≠ 0)]
    positivity
  let R := (F / (2 * M)) ^ (1 / (j : ℝ))
  have hR : 0 < R := by unfold R; positivity
  have hRj : M * R ^ j = F / 2 := by
    unfold R
    rw [← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ hj'.ne', Real.rpow_one]
    field_simp
  have hR₃ : R ^ 3 = F ^ (3 / (j : ℝ)) / (2 ^ (3 / (j : ℝ)) * M ^ (3 / (j : ℝ))) := by
    unfold R
    rw [← Real.rpow_mul_natCast (by positivity), show 1 / (j : ℝ) * (↑(3:ℕ) : ℝ) = 3 / j by
      push_cast; ring, Real.div_rpow hf.le (by positivity), Real.mul_rpow (by norm_num) hM.le]
  have ht := h R hR
  rw [hRj, ← sub_le_iff_le_add', le_div_iff₀ (by positivity), hR₃,
    ← mul_div_assoc, div_le_iff₀ (by positivity)] at ht
  rw [Real.rpow_add hf, Real.rpow_one, gnConstant]
  linarith only [ht]

private theorem optimize (hj : 0 < j) {M F W : ℝ}
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hW : 0 ≤ W)
    (h : ∀ R : ℝ, 0 < R → F ≤ M * R ^ j + averageConstant j * W / R ^ 3) :
    F ^ (1 + 3 / (j : ℝ)) ≤ gnConstant j * M ^ (3 / (j : ℝ)) * W := by
  have hc : Continuous (fun y : ℝ => gnConstant j * y ^ (3 / (j : ℝ)) * W) :=
    (continuous_const.mul (Real.continuous_rpow_const (by positivity))).mul continuous_const
  apply ge_of_tendsto (hc.continuousWithinAt (x := M) (s := Ioi M))
  filter_upwards [self_mem_nhdsWithin] with y hy
  refine optimize_positive hj (hM.trans_lt hy) hF hW (fun R hR => (h R hR).trans ?_)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (le_of_lt hy) (pow_nonneg hR.le _)) _

/-- Gagliardo–Nirenberg on every integrable slice of a nonnegative phase function. -/
theorem spatial_gagliardo_nirenberg (hj : 0 < j) (hg : BoundedPhaseDerivatives j g)
    (hn : ∀ z, 0 ≤ g z) {v : Vel} (hi : Integrable fun x => g (x,v)) :
    spatialSup g v ^ (1 + 3 / (j : ℝ)) ≤
      gnConstant j * spatialDerivativeNorm j g ^ (3 / (j : ℝ)) * ∫ x, g (x,v) := by
  have hM := (norm_nonneg _).trans (hg.spatial_bound v 0)
  have hF := (hn (0,v)).trans (hg.le_spatialSup 0 v)
  have hW : 0 ≤ ∫ x, g (x,v) := integral_nonneg fun x => hn _
  have hs : ContDiff ℝ j (fun x => g (x,v)) := hg.1.comp (contDiff_id.prodMk contDiff_const)
  apply optimize hj hM hF hW
  intro R hR
  exact ciSup_le fun x => spatial_average hs hi (fun _ => hn _) (hg.spatial_bound v) x hR

/-- The weighted spatial supremum is integrable with the explicit
Gagliardo–Nirenberg estimate of the initial regularity remark. -/
theorem weighted_gagliardo_nirenberg (hj : 0 < j) (hg : BoundedPhaseDerivatives j g)
    (hn : ∀ z, 0 ≤ g z)
    (hi : Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * g z) (volume.prod volume)) :
    Integrable (fun v => bracket v ^ 2 * spatialSup g v ^ (1 + 3 / (j : ℝ))) ∧
      (∫ v, bracket v ^ 2 * spatialSup g v ^ (1 + 3 / (j : ℝ))) ≤
        gnConstant j * spatialDerivativeNorm j g ^ (3 / (j : ℝ)) *
          ∫ z : Vel × Vel, bracket z.2 ^ 2 * g z ∂volume.prod volume := by
  let C := gnConstant j * spatialDerivativeNorm j g ^ (3 / (j : ℝ))
  let A := fun v => bracket v ^ 2 * spatialSup g v ^ (1 + 3 / (j : ℝ))
  have hm : Measurable A := by
    have hS := hg.measurable_spatialSup
    unfold A bracket
    fun_prop
  have hA (v) : 0 ≤ A v := mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg ((hn (0,v)).trans (hg.le_spatialSup 0 v)) _)
  have ha : ∀ᵐ v, A v ≤ C * ∫ x, bracket v ^ 2 * g (x,v) := by
    filter_upwards [hi.prod_left_ae] with v hv
    have hiv : Integrable fun x => g (x,v) := by
      have hb : 0 < bracket v ^ 2 := pow_pos (bracket_pos v) _
      change Integrable (fun x => bracket v ^ 2 * g (x,v)) at hv
      exact (hv.const_mul (bracket v ^ 2)⁻¹).congr
        (Eventually.of_forall fun x => inv_mul_cancel_left₀ hb.ne' (g (x,v)))
    rw [integral_const_mul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (spatial_gagliardo_nirenberg hj hg hn hiv) (sq_nonneg _)
  have hb := hi.integral_prod_right.const_mul C
  have hiA : Integrable A := hb.mono' hm.aestronglyMeasurable
    (ha.mono fun v hv => by rw [Real.norm_of_nonneg (hA v)]; exact hv)
  refine ⟨hiA, ?_⟩
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  exact integral_mono_ae hiA hb ha

end BoltzmannSoft.Initial
