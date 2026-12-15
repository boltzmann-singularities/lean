module

public import BoltzmannBlowup.Fluid.Renormalized.Data

/-!
# Normalising functions and their characteristic chain rule

For the particular solution in Remark 4, `sec:conclude`, the signed
source is integrable globally. We may therefore test the equation with
any continuously differentiable function of bounded derivative on the
positive ray, including the identity. This yields `Normalizer.bounded`
for the GSR choice and `MildData.derivative` along free flights.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {ε T U B t : ℝ} {F : Gas} {Γ γ : ℝ → ℝ}

/-- A function on the positive half-line with continuous bounded derivative. -/
structure Bounded (Γ γ : ℝ → ℝ) : Prop where
  /-- The derivative can be taken from the right at zero. -/
  derivative : ∀ z ∈ Ici 0, HasDerivWithinAt Γ (γ z) (Ici 0) z
  /-- Continuity of the derivative. -/
  continuous : ContinuousOn γ (Ici 0)
  /-- A uniform bound suffices for the positive mild solution. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Ici 0, |γ z| ≤ C

/-- The GSR normalising functions have bounded derivative. -/
theorem Normalizer.bounded (h : Normalizer Γ γ) : Bounded Γ γ := by
  obtain ⟨C,hC,hc⟩ := h.bound
  refine ⟨h.derivative, h.continuous,C,hC,fun z hz => ?_⟩
  exact (hc z hz).trans (div_le_self hC (Real.one_le_sqrt.mpr (le_add_of_nonneg_right hz)))

/-- The identity function, used to recover local mass conservation. -/
theorem Bounded.identity : Bounded id (fun _ => 1) :=
  ⟨fun z _ => (hasDerivAt_id z).hasDerivWithinAt,continuousOn_const,
    1, zero_le_one,fun _ _ => abs_one.le⟩

/-- Continuity of the normalising function. -/
theorem Bounded.value (h : Bounded Γ γ) : ContinuousOn Γ (Ici 0) :=
  fun z hz => (h.derivative z hz).continuousWithinAt

/-- At most linear growth in the density, with the additive constant
weighted by the Maxwellian. -/
theorem Bounded.growth (h : Bounded Γ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v a, 0 ≤ a → |M v * Γ (a / M v)| ≤ C * (a + M v) := by
  obtain ⟨K,hK,hk⟩ := h.bound
  refine ⟨K + |Γ 0|, by positivity, fun v a ha => ?_⟩
  have hv := M_pos v
  have hm : a / M v ∈ Ici 0 := div_nonneg ha hv.le
  have hs := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    h.derivative (fun z hz => hk z hz) (show (0:ℝ) ∈ Ici 0 from le_rfl) hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg (show 0 ≤ a/M v from hm)] at hs
  have ht := abs_sub_abs_le_abs_sub (Γ (a / M v)) (Γ 0)
  have hb : |Γ (a/M v)| ≤ K * (a/M v) + |Γ 0| := by linarith only [ht,hs]
  rw [abs_mul,abs_of_pos hv]
  refine (mul_le_mul_of_nonneg_left hb hv.le).trans ?_
  rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hv.ne']
  linarith only [mul_nonneg hK hv.le, mul_nonneg (abs_nonneg (Γ 0)) ha]

namespace MildData

/-- Continuity of an arbitrary continuous function of F/M. -/
theorem ratio_cont (h : MildData ε T U B F) (hc : ContinuousOn Γ (Ici 0)) :
    ContinuousOn (fun p : ℝ × Phase => Γ (F p.1 p.2.1 p.2.2 / M p.2.2))
      (Icc 0 U ×ˢ univ) := by
  have hm : Continuous (fun p : ℝ × Phase => M p.2.2) := continuous_M.comp continuous_snd.snd
  exact hc.comp (h.continuous.div hm.continuousOn (fun _ _ => (M_pos _).ne'))
    (fun _ hp => (div_pos (h.positive _ hp.1 _ _) (M_pos _)).le)

/-- Joint continuity of the normalised density. -/
theorem normalized_cont (h : MildData ε T U B F) (hn : Bounded Γ γ) :
    ContinuousOn (Function.uncurry (normalized Γ F)) (Icc 0 U ×ˢ univ) :=
  (continuous_M.comp continuous_snd.snd).continuousOn.mul (h.ratio_cont hn.value)

/-- A global integrable bound for the renormalised source, stronger than
the local statement required by the definition. -/
theorem source_int (h : MildData ε T U B F) (hn : Bounded Γ γ) :
    Integrable (Function.uncurry (source γ F)) (slab 0 U) := by
  obtain ⟨K,hK,hk⟩ := hn.bound
  have hm := (continuous_meas (h.ratio_cont hn.continuous)).mul h.raw_int.aestronglyMeasurable
  refine (h.raw_int.norm.const_mul K).mono' hm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with p hp
  simp only [Function.uncurry,source,raw,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hk _ (div_pos (h.positive _ hp _ _) (M_pos _)).le)
    (abs_nonneg _)

/-- Renormalised characteristic derivative at every regular time. -/
theorem derivative (h : MildData ε T U B F) (hn : Bounded Γ γ) (z : Phase)
    (ht : t ∈ Mild.regularTimes T U) :
    HasDerivWithinAt (fun s => normalized Γ F s (flight ε s z))
      ((ε^2)⁻¹ * source γ F t (flight ε t z)) (Icc 0 U) t := by
  have h₁ := (h.flow t ht.1 ht.2 z.1 z.2).div_const (M z.2)
  have h₂ : MapsTo (fun s => F s (freeX ε s z.1 z.2) z.2 / M z.2) (Icc 0 U) (Ici 0) :=
    fun s hs => (div_pos (h.positive _ hs _ _) (M_pos _)).le
  have hd := ((hn.derivative _ (h₂ ht.1)).comp t h₁ h₂).const_mul (M z.2)
  convert hd using 1
  · rfl
  · have hm := M_pos z.2
    simp only [source,flight]
    field_simp

end MildData

end BoltzmannBlowup.Fluid.Renormalized
