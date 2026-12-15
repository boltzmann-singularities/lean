module

public import BoltzmannBlowup.Fluid.LerayMicro.Basic

/-!
# Uniform slab estimates for microscopic compactness

For Remark 4 (`sec:conclude`) the entropy and production estimates of
`LerayEntropy.Family` are the only gas bounds used here. We continue
the two endpoint slices constantly outside the chosen interval.
This gives jointly measurable representatives on the whole space
while preserving every physical value on the slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- Scaled entropy density. The absolute value only affects exceptional
points outside the set of nonnegative densities. -/
def entropyMass (ε : ℝ) (F : Gas) (p : ST × Vel) :=
  |entropyTerm p.2 (field F p)| / ε^2

/-- Scaled squared collision rate on the product with collision pairs. -/
def collisionMass (ε : ℝ) (F : Gas) (p : ST × LerayEntropy.Pair) :=
  rate ε F p.1.1 p.1.2 p.2 ^ 2

/-- Constant extension from the slab, using its endpoints. -/
def extend (U : ℝ) (F : Gas) : Gas := fun t => F (max 0 (min t U))

/-- Inputs for the proof of the projection estimate on one slab. -/
structure Data (ε U C : ℝ) (F : Gas) : Prop where
  /-- Positive scale. -/
  positive : 0 < ε
  /-- Nonnegative slab length. -/
  ordered : 0 ≤ U
  /-- Nonnegativity almost everywhere on the full slab. -/
  nonnegative : ∀ᵐ p ∂full U, 0 ≤ field F p
  /-- Uniform bound for the square-root fluctuations. -/
  control : Control C (fluct ε F)
  /-- Integrated scaled entropy estimate. -/
  entropy : Integrable (entropyMass ε F) (full U) ∧
    (∫ p, entropyMass ε F p ∂full U) ≤ U*C
  /-- Integrated rate estimate. -/
  collision : Integrable (collisionMass ε F) ((slab U).prod collisionVolume) ∧
    (∫ p, collisionMass ε F p ∂(slab U).prod collisionVolume) ≤ C

variable {ε U C : ℝ} {F H : Gas} {e : ℕ → ℝ} {G : ℕ → Gas}

/-- The continuation preserves all values on the original interval. -/
theorem extend_eq (F : Gas) {t : ℝ} (ht : t ∈ Icc 0 U) : extend U F t = F t := by
  rw [extend,min_eq_left ht.2,max_eq_right ht.1]

/-- The continued function is jointly measurable. -/
theorem extend_meas (h : Renormalized ε 0 U F) : Measurable (field (extend U F)) := by
  obtain ⟨K,hm,he⟩ := h.joint
  have hi (t : ℝ) : max 0 (min t U) ∈ Icc 0 U :=
    ⟨le_max_left ..,max_le h.ordered (min_le_right ..)⟩
  have hh := hm.comp (f := fun p : ST × Vel =>
    (max 0 (min p.1.1 U),p.1.2,p.2)) (by fun_prop)
  simpa only [Function.comp_def,he _ (hi _)] using! hh

/-- Control by the energy at every extended time. -/
theorem control_extend (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) :
    Control C (fluct (e n) (extend U (G n))) := by
  have hm := extend_meas (h.solution n U hU)
  refine ⟨(hm.sqrt.sub (continuous_sqrtM.measurable.comp measurable_snd)).div_const _,?_⟩
  exact fun t => h.fluct_slice n (le_max_left 0 (min t U))

/-- Nonnegativity on the full slab, including the velocity variable. -/
theorem extend_nonneg (h : Renormalized ε 0 U F) :
    ∀ᵐ p ∂full U, 0 ≤ field (extend U F) p := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc 0 U))
    (volume : Measure Vel) (volume : Measure Vel)
  have hm := (extend_meas h).comp hp.symm.measurable
  have he : ∀ᵐ z ∂window volume U, 0 ≤ extend U F z.1 z.2.1 z.2.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hm)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change ∀ᵐ z : Phase ∂volume.prod volume, 0 ≤ extend U F t z.1 z.2
    rw [extend_eq _ ht]
    exact h.nonnegative _ ht
  exact hp.quasiMeasurePreserving.ae he

/-- Nonnegativity of the scaled entropy majorant everywhere. -/
theorem entropyMass_nonneg (ε : ℝ) (F : Gas) (p : ST × Vel) :
    0 ≤ entropyMass ε F p := div_nonneg (abs_nonneg _) (sq_nonneg _)

/-- The uniform entropy bound integrated over the whole slab. -/
theorem entropy_extend (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) :
    Integrable (entropyMass (e n) (extend U (G n))) (full U) ∧
    (∫ p, entropyMass (e n) (extend U (G n)) p ∂full U) ≤ U*C := by
  have ha := h.solution n U hU
  have hm := extend_meas ha
  have hM : Measurable (fun p : ST × Vel => M p.2) := continuous_M.measurable.comp measurable_snd
  have he : Measurable (entropyMass (e n) (extend U (G n))) :=
    (continuous_abs.measurable.comp (((hm.mul (hm.div hM).log).sub hm).add hM)).div_const _
  refine full_integral hU he (entropyMass_nonneg _ _) ?_
  intro t
  let s := max 0 (min t U)
  have hs : s ∈ Icc 0 U := ⟨le_max_left ..,max_le hU (min_le_right ..)⟩
  refine ⟨(ha.entropy_law.finite s hs).abs.div_const _,?_⟩
  refine le_trans (le_of_eq ?_) (h.entropy_le n hs.1)
  change (∫ z : Phase, |entropyTerm z.2 (G n s z.1 z.2)| / e n ^ 2 ∂volume.prod volume) = _
  rw [integral_div]
  refine congrArg (fun a => a / e n ^ 2) (integral_congr_ae ?_)
  filter_upwards [ha.nonnegative _ hs] with z hz
  exact abs_of_nonneg (Renormalized.entropy_nonneg _ hz)

/-- The rate estimate is unchanged on the slab. -/
theorem collision_extend (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) :
    Integrable (collisionMass (e n) (extend U (G n))) ((slab U).prod collisionVolume) ∧
    (∫ p, collisionMass (e n) (extend U (G n)) p ∂(slab U).prod collisionVolume) ≤ C := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc 0 U))
    (volume : Measure Vel) collisionVolume
  let r (p : Space LerayEntropy.Pair) := flatten (rate (e n) (G n)) p ^ 2
  obtain ⟨hi,he⟩ := h.rate_window n hU
  have hc : r ∘ MeasurableEquiv.prodAssoc =ᵐ[(slab U).prod collisionVolume]
      collisionMass (e n) (extend U (G n)) := by
    have ht : ∀ᵐ p ∂(slab U).prod collisionVolume, p.1.1 ∈ Icc 0 U :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Icc))
    filter_upwards [ht] with p hh
    simp only [collisionMass,rate,extend_eq _ hh]
    rfl
  exact ⟨(hp.integrable_comp_of_integrable (show Integrable r _ from hi.integrable_sq)).congr hc,
    (integral_congr_ae hc).symm.trans_le ((hp.integral_comp' r).trans_le he)⟩

/-- Every member of the family supplies the data used here. -/
theorem data (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) :
    Data (e n) U C (extend U (G n)) :=
  ⟨h.positive n,hU,extend_nonneg (h.solution n U hU),control_extend h n hU,
    entropy_extend h n hU,collision_extend h n hU⟩

/-- Square integrability of almost every velocity profile. -/
theorem Control.fibres (h : Control C H) (hU : 0 ≤ U) :
    ∀ᵐ z ∂slab U, SquareBound volume (H z.1 z.2) (density H z) := by
  filter_upwards [(h.energy hU).int.prod_right_ae] with z hz
  exact ⟨h.meas.comp (f := fun v => (z,v)) (by fun_prop),hz,le_rfl⟩

end BoltzmannBlowup.Fluid.LerayMicro
