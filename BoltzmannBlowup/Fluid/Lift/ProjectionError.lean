module

public import BoltzmannBlowup.Fluid.Lift.Projection

/-!
# Gradient error for the transverse projection

For §3, `sec:inverse`, `eq:net`, the loss from the transverse projection
is bounded by the initial divergence. The remaining band truncation
error vanishes by dominated convergence. The main estimate
`projection_error` is coordinatewise in the L² norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.Lift

/-- Real L² norm, always used with a separate finiteness argument. -/
def normTwo {E : Type} [NormedAddCommGroup E] (f : Vel → E) : ℝ :=
  (eLpNorm f 2 volume).toReal

/-- Plancherel in the L² norm convention of X. -/
theorem normTwo_fourier (f : 𝓢(Vel,ℂ)) : normTwo (𝓕 f : 𝓢(Vel,ℂ)) = normTwo f := by
  rw [normTwo, normTwo, real_eLpNorm_eq ((𝓕 f).memLp 2 volume) (by norm_num) (by norm_num),
    real_eLpNorm_eq (f.memLp 2 volume) (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, integral_norm_sq_fourier]

/-- Triangle inequality under a pointwise majorant. -/
theorem normTwo_pair {a b c : Vel → ℂ} (ha : AEStronglyMeasurable a volume)
    (hb : MemLp b 2 volume) (hc : MemLp c 2 volume)
    (h : ∀ x, ‖a x‖ ≤ ‖b x‖ + ‖c x‖) : normTwo a ≤ normTwo b + normTwo c := by
  have hm := real_eLpNorm_mono ha (hb.norm.add hc.norm) (fun x => by
    simpa only [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
      (norm_nonneg _))] using h x)
  have ht := real_eLpNorm_add_le (by norm_num) hb.norm hc.norm
  rw [eLpNorm_norm b hb.aestronglyMeasurable, eLpNorm_norm c hc.aestronglyMeasurable] at ht
  exact hm.trans ht

/-- Drop the low and high spatial frequency tails of one derivative. -/
def residual (f : 𝓢(Vel,ℂ)) (i : Fin 3) (R : ℝ) (k : Vel) : ℂ :=
  (bandCut R k - 1) • 𝓕 (direction i f) k

private theorem residual_bound (f : 𝓢(Vel,ℂ)) (i : Fin 3) (R : ℝ) (k : Vel) :
    ‖residual f i R k‖ ≤ ‖𝓕 (direction i f) k‖ := by
  obtain ⟨ha, hb⟩ := bandCut_bounds R k
  rw [residual, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Integrability of the discarded frequency tails. -/
theorem residual_mem (f : 𝓢(Vel,ℂ)) (i : Fin 3) (R : ℝ) :
    MemLp (residual f i R) 2 volume := by
  have hc := (bandCut_smooth R).continuous
  exact ((𝓕 (direction i f)).memLp 2 volume).mono (by unfold residual; fun_prop)
    (ae_of_all _ (residual_bound f i R))

/-- The discarded tails tend to zero in L². -/
theorem residual_tendsto (f : 𝓢(Vel,ℂ)) (i : Fin 3) :
    Tendsto (fun R => normTwo (residual f i R)) atTop (𝓝 0) := by
  refine tendsto_real_eLpNorm_zero (f := residual f i) (by norm_num) (by norm_num)
    ((𝓕 (direction i f)).memLp 2 volume)
    (.of_forall fun R => (residual_mem f i R).aestronglyMeasurable)
    (.of_forall fun R => ae_of_all _ (residual_bound f i R)) ?_
  refine ae_of_all _ fun k => tendsto_const_nhds.congr' ?_
  by_cases hk : k = 0
  · subst k
    exact Eventually.of_forall fun _ => by simp [residual, direction_fourier]
  · filter_upwards [bandCut_eventually hk] with R hR
    simp [residual, hR]

/-- Fourier transform all components. -/
def transform (f : Triple) : Triple := fun j => 𝓕 (f j)

/-- Coordinate derivative of the projected spatial error. -/
def error (f : Triple) {R : ℝ} (hR : 0 < R) (i j : Fin 3) : 𝓢(Vel,ℂ) :=
  direction i (𝓕⁻ ((project (transform f) hR).modes j)) - direction i (f j)

/-- Fourier identity separating the band and longitudinal errors. -/
theorem error_fourier (f : Triple) {R : ℝ} (hR : 0 < R) (i j : Fin 3) (k : Vel) :
    𝓕 (error f hR i j) k =
      residual (f j) i R k - (bandCut R k * (k i * k j / ‖k‖^2)) • 𝓕 (divergence f) k := by
  rw [error, FourierTransform.fourier_sub, sub_apply, direction_fourier,
    FourierTransform.fourier_fourierInv_eq, project_apply, projectedMode, residual,
    direction_fourier, divergence_fourier]
  unfold transform
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem symbol_bound (R : ℝ) (i j : Fin 3) (k : Vel) :
    ‖bandCut R k * (k i * k j / ‖k‖^2)‖ ≤ 1 := by
  obtain ⟨ha, hb⟩ := bandCut_bounds R k
  rw [norm_mul, Real.norm_of_nonneg ha]
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  by_cases hk : k = 0
  · simp [hk]
  rw [norm_div, norm_mul, Real.norm_of_nonneg (sq_nonneg _), div_le_one
    (sq_pos_of_pos (norm_pos_iff.mpr hk)), sq]
  exact mul_le_mul (PiLp.norm_apply_le k i) (PiLp.norm_apply_le k j)
    (norm_nonneg _) (norm_nonneg _)

/-- L² estimate for a component of the gradient error. -/
theorem projection_error (f : Triple) {R : ℝ} (hR : 0 < R) (i j : Fin 3) :
    normTwo (error f hR i j) ≤ normTwo (residual (f j) i R) + normTwo (divergence f) := by
  rw [← normTwo_fourier (error f hR i j), ← normTwo_fourier (divergence f)]
  refine normTwo_pair (𝓕 (error f hR i j)).continuous.aestronglyMeasurable
    (residual_mem _ _ _) ((𝓕 (divergence f)).memLp 2 volume) (fun k => ?_)
  rw [error_fourier]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (symbol_bound R i j k)

end BoltzmannBlowup.Fluid.Lift
