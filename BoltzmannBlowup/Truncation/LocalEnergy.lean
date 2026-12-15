module

public import BoltzmannBlowup.Sobolev.ComplexNorm
public import BoltzmannBlowup.Truncation.LocalL2

/-!
# Lower semicontinuity of spatial Sobolev energy

Remark 3 (`rem:schwartz`), §2.9 (`sec:schwartz`), passes to the
limit in the norms of (1.4), `eq:sobolev`. On the positive ball the
Gaussian in position gives convergence of the partial Fourier
transforms by dominated convergence. Fatou's lemma then gives lower
semicontinuity, including for the uncut norm. The main declarations
are `extendedMixedNorm`, `tendsto_spatialTransform_of_pointwise` and
`eventually_lt_extendedMixedNorm`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannBlowup

/-- The L²_v H^s_x norm with value infinity allowed, using the same
partial Fourier transform as `complexMixedNorm`. -/
def extendedMixedNorm (s : ℝ) (g : Vel × Vel → ℂ) : ENNReal :=
  (∫⁻ p, ENNReal.ofReal (complexSpatialEnergy s g p) ∂volume.prod volume) ^ (1/2 : ℝ)

/-- Agreement with the real-valued norm when the energy is integrable. -/
theorem extendedMixedNorm_eq {s : ℝ} {g : Vel × Vel → ℂ}
    (hi : Integrable (complexSpatialEnergy s g) (volume.prod volume)) :
    extendedMixedNorm s g = ENNReal.ofReal (complexMixedNorm s g) := by
  have hn (p : Vel × Vel) : 0 ≤ complexSpatialEnergy s g p := by
    unfold complexSpatialEnergy
    positivity
  rw [extendedMixedNorm, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hn) (by norm_num),
    complexMixedNorm, Real.sqrt_eq_rpow]

/-- Nonintegrable energy gives an infinite extended mixed norm. -/
theorem extendedMixedNorm_eq_top_iff {s : ℝ} {g : Vel × Vel → ℂ} (hg : Measurable g) :
    extendedMixedNorm s g = ⊤ ↔ ¬ Integrable (complexSpatialEnergy s g) (volume.prod volume) := by
  have hm : Measurable (complexSpatialEnergy s g) := by
    have h := spatialTransform_measurable hg
    unfold complexSpatialEnergy
    fun_prop
  have hn (p : Vel × Vel) : 0 ≤ complexSpatialEnergy s g p := by
    unfold complexSpatialEnergy
    positivity
  rw [extendedMixedNorm, ENNReal.rpow_eq_top_iff_of_pos (by norm_num),
    ← lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (Eventually.of_forall hn),
    not_not]

private theorem lt_extendedMixedNorm_iff (s : ℝ) (g : Vel × Vel → ℂ) (B : ENNReal) :
    B < extendedMixedNorm s g ↔
      B ^ (2 : ℝ) < ∫⁻ p, ENNReal.ofReal (complexSpatialEnergy s g p) ∂volume.prod volume := by
  rw [← ENNReal.rpow_lt_rpow_iff (show (0 : ℝ) < 2 by norm_num), extendedMixedNorm,
    one_div, ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {k : Kernel} {R : ℝ} {F : ι → Gas} {f : Gas} {χ : Vel × Vel → ℂ}

/-- On each fixed velocity slice, even a bounded measurable cutoff
leaves an integrable spatial Gaussian for the Fourier integral. -/
theorem tendsto_spatialTransform_of_pointwise (hF : ∀ i, GasBall k R (F i))
    (t : ℝ) (h : ∀ x v, Tendsto (fun i => F i t x v) l (𝓝 (f t x v)))
    (hm : Measurable χ) {C : ℝ} (hb : ∀ z, ‖χ z‖ ≤ C) (p : Vel × Vel) :
    Tendsto (fun i => spatialTransform (fun z => χ z * (F i t z.1 z.2 : ℂ)) p) l
      (𝓝 (spatialTransform (fun z => χ z * (f t z.1 z.2 : ℂ)) p)) := by
  have hg : Integrable (fun w : Vel => Real.exp (-‖w‖ ^ 2)) := by
    simpa only [sub_zero, one_smul] using integrable_focusing_gaussian (by norm_num : (0 : ℝ) < 1)
  have hi := (hg.comp_add_right ((1 - t) • p.2)).const_mul (C * (R * profile k p.2))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  simp only [spatialTransform, Real.fourier_eq]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · refine Eventually.of_forall fun i => Measurable.aestronglyMeasurable ?_
    have h₁ : Measurable (fun x : Vel => χ (x,p.2)) :=
      hm.comp (measurable_id.prodMk measurable_const)
    have h₂ : Measurable (fun x : Vel => F i t x p.2) :=
      ((hF i).phase_measurable t).comp (measurable_id.prodMk measurable_const)
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    fun_prop
  · refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
    rw [Circle.norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc C, mul_assoc R]
    exact mul_le_mul (hb _) ((hF i).abs_le ..) (abs_nonneg _) hC
  · exact Eventually.of_forall fun x =>
      ((h x p.2).ofReal.const_mul (χ (x,p.2))).const_smul (Real.fourierChar (-⟪x, p.1⟫))

/-- Lower semicontinuity in the form of persistence of every strict
lower bound. This works for arbitrary real Sobolev orders. -/
theorem eventually_lt_extendedMixedNorm [l.NeBot] (hF : ∀ i, GasBall k R (F i))
    (t : ℝ) (h : ∀ x v, Tendsto (fun i => F i t x v) l (𝓝 (f t x v)))
    (hm : Measurable χ) {C : ℝ} (hb : ∀ z, ‖χ z‖ ≤ C) {s : ℝ} {B : ENNReal}
    (hB : B < extendedMixedNorm s (fun z => χ z * (f t z.1 z.2 : ℂ))) :
    ∀ᶠ i in l, B < extendedMixedNorm s (fun z => χ z * (F i t z.1 z.2 : ℂ)) := by
  let G := fun (a : Gas) (z : Vel × Vel) => χ z * (a t z.1 z.2 : ℂ)
  let E := fun (a : Gas) (p : Vel × Vel) => ENNReal.ofReal (complexSpatialEnergy s (G a) p)
  have hmeas (i : ι) : Measurable (E (F i)) := by
    have h₁ : Measurable (G (F i)) := hm.mul ((hF i).phase_measurable t).complex_ofReal
    have h₂ := spatialTransform_measurable h₁
    unfold E complexSpatialEnergy
    fun_prop
  have hlim (p : Vel × Vel) : Tendsto (fun i => E (F i) p) l (𝓝 (E f p)) :=
    ENNReal.tendsto_ofReal
      (((tendsto_spatialTransform_of_pointwise hF t h hm hb p).norm.pow 2).const_mul _)
  have hfat := lintegral_liminf_le (u := l) (μ := volume.prod volume) hmeas
  have heq : (fun p => liminf (fun i => E (F i) p) l) = E f :=
    funext fun p => (hlim p).liminf_eq
  rw [heq] at hfat
  rw [lt_extendedMixedNorm_iff] at hB
  filter_upwards [eventually_lt_of_lt_liminf (hB.trans_le hfat)] with i hi
  exact (lt_extendedMixedNorm_iff ..).mpr hi

end BoltzmannBlowup
