module

public import BoltzmannBlowup.Fluid.LerayEntropy.Density

/-!
# Uniform collision dissipation

Remark 4, `sec:conclude`. The estimate `Family.rate_window` gives
GSR (2.21) for every finite window with a common constant. The finite
collision-pair hypothesis in the entropy law is used at vacuum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

variable {ε U t C : ℝ} {e : ℕ → ℝ} {G : Gas} {F : ℕ → Gas}

/-- Pull back almost everywhere nonnegativity of a velocity slice
to either of the incoming or outgoing pairs. -/
theorem product_nonneg {f : Vel → Vel → ℝ}
    (hn : ∀ᵐ z ∂volume.prod volume, 0 ≤ f z.1 z.2)
    {p : Pair → Vel × Vel} (hp : MeasurePreserving p collisionVolume (volume.prod volume)) :
    ∀ᵐ z ∂volume.prod collisionVolume, 0 ≤ Moments.product (f z.1) (p z.2) := by
  have h₁ : ∀ᵐ z : Vel × Vel × Vel ∂volume.prod (volume.prod volume), 0 ≤ f z.1 z.2.1 :=
    (measurePreserving_prodAssoc volume volume volume).symm.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae hn)
  have hs := (MeasurePreserving.id (volume : Measure Vel)).prod
    (Measure.measurePreserving_swap (μ := volume) (ν := volume) (α := Vel) (β := Vel))
  have h₂ := ((MeasurePreserving.id (volume : Measure Vel)).prod hp).quasiMeasurePreserving
  filter_upwards [h₂.ae h₁,h₂.ae (hs.quasiMeasurePreserving.ae h₁)] with z hz hw
  exact mul_nonneg hz hw

/-- The collision rate is measurable whenever the chosen gas is. -/
theorem rate_measurable (ε : ℝ) (hm : Measurable (flatten G)) :
    Measurable (flatten (rate ε G)) := by
  have hp (p : Pair → Vel × Vel) (h : Measurable p) :
      Measurable (fun z : Space Pair => Moments.product (G z.1 z.2.1) (p z.2.2)) := by
    have he : Measurable (fun z : Space Pair => p z.2.2) := h.comp measurable_snd.snd
    exact (hm.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk he.fst))).mul
      (hm.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk he.snd)))
  exact ((hp _ after_preserving.measurable).sqrt.sub
    (hp _ before_preserving.measurable).sqrt).div_const _

/-- Measurability on the slab used for the entropy inequality. -/
theorem rate_meas (h : Renormalized ε 0 U G) :
    AEStronglyMeasurable (flatten (rate ε G)) (window collisionVolume U) := by
  obtain ⟨H,hm,he⟩ := h.joint
  refine (rate_measurable (G := H) ε hm).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with z hz
  simp only [flatten,rate,he _ hz]

/-- The production controls the square of the rate on almost every slice. -/
theorem rate_slice (h : Renormalized ε 0 U G) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), SquareBound (volume.prod collisionVolume)
      (Function.uncurry (rate ε G t)) (Moments.dissipation (G t) / (ε^2)^2) := by
  filter_upwards [h.entropy_law.production,h.entropy_law.pairs,
    ae_restrict_mem measurableSet_Icc] with t hi hp ht
  obtain ⟨H,hm,he⟩ := h.joint
  have hr : Measurable (Function.uncurry (rate ε G t)) := by
    have hh : Measurable (Function.uncurry (rate ε H t)) :=
      (rate_measurable (G := H) ε hm).comp (f := fun z : Vel × Pair => (t,z)) (by fun_prop)
    have he' : rate ε H t = rate ε G t := by
      funext x p
      simp only [rate,he _ ht]
    rwa [he'] at hh
  refine SquareBound.of_le hr (hi.div_const ((ε^2)^2)) ?_ ?_
  · filter_upwards [hp,product_nonneg (h.nonnegative _ ht) after_preserving,
      product_nonneg (h.nonnegative _ ht) before_preserving] with z hz h₁ h₂
    rw [Function.uncurry_apply_pair,rate,div_pow]
    exact div_le_div_of_nonneg_right (sqrt_production h₁ h₂ hz) (sq_nonneg _)
  · rw [integral_div]
    exact le_rfl

/-- Integrated estimate retaining the precise scaling of dissipation. -/
theorem rate_bound (h : Renormalized ε 0 U G) :
    MemLp (flatten (rate ε G)) 2 (window collisionVolume U) ∧
    (∫ z, flatten (rate ε G) z ^ 2 ∂window collisionVolume U) ≤
      (∫ t in Icc 0 U, Moments.dissipation (G t)) / (ε^2)^2 := by
  have hm := rate_meas h
  have hi := h.entropy_law.dissipation.div_const ((ε^2)^2)
  have he := Moments.integrate_bounds
    (u := fun z => flatten (rate ε G) z ^ 2)
    (hm.aemeasurable.pow_const 2).aestronglyMeasurable (fun _ => sq_nonneg _) hi
    ((rate_slice h).mono fun _ ht => ⟨ht.int,ht.le⟩)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr he.1,he.2.trans ?_⟩
  rw [integral_div]

/-- The exact bound combining scaled entropy and integral collision rate. -/
theorem rate_entropy (h : Renormalized ε 0 U G) :
    entropy (G U) / ε^2 + (∫ z, flatten (rate ε G) z ^ 2 ∂window collisionVolume U)
      ≤ entropy (G 0) / ε^2 := by
  have hp := pow_pos h.knudsen 2
  have h₁ := div_le_div_of_nonneg_right
    (h.entropy_law.inequality U ⟨h.ordered,le_rfl⟩) hp.le
  have he (x : ℝ) : x / ε^2 / ε^2 = x / (ε^2)^2 := by ring
  rw [add_div,← div_eq_inv_mul,he] at h₁
  exact (add_le_add le_rfl (rate_bound h).2).trans h₁

/-- Uniform time-integrated estimate, GSR (2.21). -/
theorem Family.rate_window (h : Family e F C) (n : ℕ) (hU : 0 ≤ U) :
    MemLp (flatten (rate (e n) (F n))) 2 (window collisionVolume U) ∧
    (∫ z, flatten (rate (e n) (F n)) z ^ 2 ∂window collisionVolume U) ≤ C := by
  have hh := h.solution n U hU
  have he := div_nonneg (hh.entropy_slice ⟨hU,le_rfl⟩) (sq_nonneg (e n))
  exact ⟨(rate_bound hh).1,
    (le_add_of_nonneg_left he).trans ((rate_entropy hh).trans (h.entropy_le n le_rfl))⟩

end BoltzmannBlowup.Fluid.LerayEntropy
