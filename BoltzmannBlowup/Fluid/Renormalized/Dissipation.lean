module

public import BoltzmannBlowup.Fluid.Renormalized.Basic
public import BoltzmannBlowup.Fluid.Moments.Production

/-!
# Nonnegativity of production and the entropy bound

The entropy law in Remark 4, `sec:conclude`, yields a uniform bound
for each continuation. `entropy_le` uses nonnegativity on a set of
full measure in phase space, without requiring a positive lower bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

open Energy

variable {ε S U t a b : ℝ} {F : Gas}

/-- Pointwise sign of the real-valued production formula. The separate
finite-pair condition of `Entropy` excludes infinite physical production. -/
theorem signed_log_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a-b) * Real.log (a/b) / 4 := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h]
  rcases hb.eq_or_lt with h | hb
  · simp [← h]
  refine div_nonneg ?_ (by norm_num)
  rcases le_total b a with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (Real.log_nonneg ((one_le_div hb).mpr h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (Real.log_nonpos (div_pos ha hb).le ((div_le_one hb).mpr h))

/-- Nonnegative velocity data give nonnegative production almost everywhere. -/
theorem production_ae {f : Vel → ℝ} (hn : ∀ᵐ v, 0 ≤ f v) :
    ∀ᵐ p ∂collisionVolume, 0 ≤ Moments.production f p := by
  have h : ∀ᵐ z ∂volume.prod volume, 0 ≤ Moments.product f z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
      Measure.quasiMeasurePreserving_snd.ae hn] with z hz hw
    exact mul_nonneg hz hw
  filter_upwards [after_preserving.quasiMeasurePreserving.ae h,
    before_preserving.quasiMeasurePreserving.ae h] with p ha hb
  exact signed_log_nonneg ha hb

/-- The integrated real formula is nonnegative. -/
theorem dissipation_nonneg {f : Vel → Vel → ℝ} (hm : Measurable (Function.uncurry f))
    (hn : ∀ᵐ z ∂volume.prod volume, 0 ≤ f z.1 z.2) : 0 ≤ Moments.dissipation f := by
  apply integral_nonneg_of_ae
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_le measurable_const (Moments.production_meas hm))).mpr ?_
  exact (Measure.ae_ae_of_ae_prod hn).mono fun _ hx => production_ae hx

/-- Measurability of each full phase-space slice. -/
theorem slice_measurable (h : Renormalized ε S U F) (ht : t ∈ Icc S U) :
    Measurable (Function.uncurry (F t)) := by
  obtain ⟨G,hg,he⟩ := h.joint
  rw [← he t ht]
  exact hg.comp (f := fun z : Phase => (t,z)) (by fun_prop)

/-- Nonnegative dissipation on every slice. -/
theorem dissipation_slice (h : Renormalized ε S U F) (ht : t ∈ Icc S U) :
    0 ≤ Moments.dissipation (F t) :=
  dissipation_nonneg (h.slice_measurable ht) (h.nonnegative _ ht)

/-- Nonnegativity of the relative entropy density, including at zero. -/
theorem entropy_nonneg {a : ℝ} (v : Vel) (ha : 0 ≤ a) : 0 ≤ entropyTerm v a := by
  rcases ha.eq_or_lt with h | h
  · simpa [← h,entropyTerm] using (M_pos v).le
  · exact Moments.entropyTerm_nonneg v h

/-- Nonnegativity of the relative entropy at any admissible time. -/
theorem entropy_slice (h : Renormalized ε S U F) (ht : t ∈ Icc S U) :
    0 ≤ entropy (F t) :=
  integral_nonneg_of_ae ((h.nonnegative _ ht).mono fun _ ha => entropy_nonneg _ ha)

/-- Bound each later entropy by the initial value on the slab. -/
theorem entropy_le (h : Renormalized ε S U F) (ht : t ∈ Icc S U) :
    entropy (F t) ≤ entropy (F S) := by
  have hd : 0 ≤ ∫ s in Icc S t, Moments.dissipation (F s) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact h.dissipation_slice (Icc_subset_Icc le_rfl ht.2 hs)
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) hd)).trans
    (h.entropy_law.inequality _ ht)

end BoltzmannBlowup.Fluid.Renormalized
