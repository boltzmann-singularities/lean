module

public import BoltzmannBlowup.Fluid.Averaging.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.CompactOpen

/-!
# Translation continuity for the averaging kernel

For Remark 4 of `sec:conclude`, the kernel produced by pairing two
averaging operators has a singularity along coincident flight times.
Absolute continuity and finiteness suffice to test its translations
uniformly against bounded measurable functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace BoltzmannBlowup.Fluid.Averaging

/-- Product Lebesgue measure on space-time is translation invariant. -/
theorem spaceTime_rightInvariant : (volume : Measure ST).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

attribute [scoped instance] spaceTime_rightInvariant

/-- Strong continuity of translating an integrable function on space-time. -/
theorem translate_l1 {g : ST → ℝ} (hg : Integrable g) :
    Tendsto (fun a : ST => ∫ z, |g (z + a) - g z|) (𝓝 0) (𝓝 0) := by
  let d : ST → C(ST, ST) := fun a => ⟨fun z => z + a, by fun_prop⟩
  have hd : Continuous d := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ST × ST => p.2 + p.1)
    fun_prop
  have hp : ∀ a, MeasurePreserving (d a) volume volume :=
    measurePreserving_add_right volume
  have hg' := memLp_one_iff_integrable.mpr hg
  have h : Continuous (fun a => Lp.compMeasurePreserving (d a) (hp a) (hg'.toLp g)) :=
    continuous_const.compMeasurePreservingLp hd hp (by simp)
  have ht := tendsto_iff_dist_tendsto_zero.mp (h.tendsto 0)
  refine ht.congr fun a => ?_
  rw [dist_eq_norm, Lp.toLp_compMeasurePreserving, Lp.toLp_compMeasurePreserving,
    ← MemLp.toLp_sub]
  have hi : Integrable (g ∘ d a - g ∘ d 0) :=
    (hg.comp_add_right a).sub (hg.comp_add_right (0 : ST))
  change ‖hi.toL1 _‖ = _
  rw [L1.norm_of_fun_eq_integral_norm]
  simp [d]

/-- Translation of a finite absolutely continuous measure, tested against the unit ball of L∞. -/
theorem test_translate {μ : Measure ST} [IsFiniteMeasure μ] (hμ : μ ≪ volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : ST), ∀ u : ST → ℝ, Measurable u → (∀ z, |u z| ≤ 1) →
      |∫ z, u (z - a) - u z ∂μ| ≤ δ := by
  let g := fun z => (μ.rnDeriv volume z).toReal
  have hg : Integrable g := integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv
    (measure_ne_top μ _))
  filter_upwards [(translate_l1 hg).eventually (gt_mem_nhds hδ)] with a ha u hm hu
  have hb : ∀ᵐ z ∂volume, ‖u z‖ ≤ 1 := .of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hu z
  have hi := hg.mul_bdd hm.aestronglyMeasurable hb
  have hi' := (hg.comp_add_right a).mul_bdd hm.aestronglyMeasurable hb
  have hi'' := hg.mul_bdd (hm.comp (measurable_id.sub_const a)).aestronglyMeasurable
    (c := 1) (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hu _)
  dsimp only [Function.comp_apply, id_eq] at hi''
  have he : (∫ z, u (z - a) - u z ∂μ) = ∫ z, (g (z + a) - g z) * u z := by
    rw [← integral_toReal_rnDeriv_mul hμ]
    change (∫ z, g z * (u (z - a) - u z)) = _
    simp only [mul_sub, sub_mul]
    rw [integral_sub hi'' hi, integral_sub hi' hi]
    congr 1
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun z => g z * u (z - a)) a (μ := volume)).symm
  rw [he]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (((hg.comp_add_right a).sub hg).mul_bdd hm.aestronglyMeasurable hb).abs
    ((hg.comp_add_right a).sub hg).abs (fun z => ?_)).trans ha.le)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu z)

end BoltzmannBlowup.Fluid.Averaging
