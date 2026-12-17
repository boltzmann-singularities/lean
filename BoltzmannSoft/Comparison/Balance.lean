module

public import BoltzmannSoft.Comparison.Pointwise
public import BoltzmannSoft.Conservation.Balance

/-!
# Cancellation in the comparison through the focus

In §2.3 of Theorem 1 (`theo:main`), the frequency bound following
(2.6), `eq:log`, is integrable in time. The velocity estimates are
needed only for almost every time, so the slice at one is harmless.
We cancel the diagonal terms of (1.1), `eq:be`, for the constructed
gas and for its common part with the competitor.

Main declarations `FrequencyBound`, `diagonal_cancellation` and
`residual_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Comparison

variable {k : Kernel} {R t T M : ℝ} {f h : Gas} {B : ℝ → ℝ}

/-- Product of time measure on the slab with phase volume. -/
abbrev slab (t : ℝ) : Measure (ℝ × Vel × Vel) :=
  (volume.restrict (Icc 0 t)).prod (volume.prod volume)

/-- Joint measurability of the mixed loss term. -/
theorem sink_measurable (k : Kernel) (hf : BorelGas f) (hh : BorelGas h) :
    BorelGas (sink k f h) :=
  Measurable.mul hf (loss_measurable k hh)

/-- The properties of the envelope used at a fixed time, which need
only hold almost everywhere on the time interval. -/
structure SliceBound (k : Kernel) (f : Gas) (t C : ℝ) : Prop where
  /-- Absolute convergence of the gain integral. -/
  gain_integrable : ∀ x v, Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure
  /-- Absolute convergence of the frequency integral. -/
  loss_integrable : ∀ x v, Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w)
  /-- A common frequency bound at all positions and velocities. -/
  bound : ∀ x v, loss k f t x v ≤ C

/-- A time-dependent frequency majorant for the ball. For the existence
ball, rearrangement and (2.1), `eq:line`, supply this bound. -/
structure FrequencyBound (k : Kernel) (R T : ℝ) (B : ℝ → ℝ) : Prop where
  /-- Nonnegativity on the whole time interval. -/
  nonneg : ∀ s ∈ Icc 0 T, 0 ≤ B s
  /-- Local integrability even if the interval contains the focusing time. -/
  integrable : IntegrableOn B (Icc 0 T)
  /-- The bound holds away from a null set of times. -/
  on_ball : ∀ ⦃f : Gas⦄, GasBall k R f →
    ∀ᵐ s ∂volume.restrict (Icc 0 T), SliceBound k f s (B s)

/-- The gain has the same finite phase integral as the loss, provided
the loss has a finite phase integral on this time slice. -/
theorem gain_balance {C : ℝ} (hf : GasBall k R f) (ht : SliceBound k f t C)
    (hL : Integrable (slice (sink k f f) t) (volume.prod volume)) :
    Integrable (slice (gain k f f) t) (volume.prod volume) ∧
    total (gain k f f) t = total (sink k f f) t := by
  let μ := (volume : Measure Vel).prod (volume : Measure Vel)
  have hmG : AEStronglyMeasurable (slice (gain k f f) t) μ :=
    (slice_measurable hf.gain_measurable t).aestronglyMeasurable
  have hmL : AEStronglyMeasurable (slice (sink k f f) t) μ := hL.aestronglyMeasurable
  have hnG : 0 ≤ᵐ[μ] slice (gain k f f) t :=
    Eventually.of_forall fun _ => hf.gain_nonneg t _ _
  have hnL : 0 ≤ᵐ[μ] slice (sink k f f) t :=
    Eventually.of_forall fun _ => sink_nonneg k (hf.nonneg t) (hf.nonneg t) _ _
  have he : (∫⁻ z, ENNReal.ofReal (slice (gain k f f) t z) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (slice (sink k f f) t z) ∂μ := by
    rw [lintegral_prod _ hmG.aemeasurable.ennreal_ofReal,
      lintegral_prod _ hmL.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun x => ?_
    have hb : Measurable (f t x) :=
      (slice_measurable hf.1 t).comp (show Measurable (fun v : Vel => (x,v)) by fun_prop)
    simpa only [one_mul, slice, sink] using collision_balance k f t x
      (fun _ => 1) hb (hf.nonneg t x) measurable_const (fun _ => zero_le_one)
      (fun _ _ _ _ => rfl) (ht.gain_integrable x) (ht.loss_integrable x)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmG hnG).mp ?_, ?_⟩
  · rw [he]
    exact (lintegral_ofReal_ne_top_iff_integrable hmL hnL).mpr hL
  · unfold total
    rw [integral_eq_lintegral_of_nonneg_ae hnG hmG,
      integral_eq_lintegral_of_nonneg_ae hnL hmL, he]

/-- Pulling a gas back to free lines preserves Borel measurability. -/
theorem transported_measurable (hf : BorelGas f) : Measurable (transported f) :=
  Measurable.comp hf (show Measurable (fun z : ℝ × Vel × Vel =>
    (z.1,z.2.1 + z.1 • z.2.2,z.2.2)) by fun_prop)

/-- An integrable upper bound on the phase integral of a nonnegative
gas gives joint integrability after free transport. -/
theorem transported_integrable {A : ℝ → ℝ} (hf : BorelGas f)
    (hn : ∀ s ∈ Icc 0 t, ∀ x v, 0 ≤ f s x v)
    (hA : IntegrableOn A (Icc 0 t))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (slice f s) (volume.prod volume) ∧ total f s ≤ A s) :
    Integrable (transported f) (slab t) := by
  have hm : AEStronglyMeasurable (transported f) (slab t) :=
    (transported_measurable hf).aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [hb] with s hs
    exact (measurePreserving_flight_shear s).integrable_comp_of_integrable hs.1
  · refine hA.integrable.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,hb] with s hs hbs
    have hn' (z : Vel × Vel) : 0 ≤ transported f (s,z) := hn s hs _ _
    have he (z : Vel × Vel) : ‖transported f (s,z)‖ = transported f (s,z) :=
      Real.norm_of_nonneg (hn' z)
    have hz : 0 ≤ ∫ z : Vel × Vel, transported f (s,z) ∂volume.prod volume :=
      integral_nonneg hn'
    simp only [he, Real.norm_of_nonneg hz]
    exact (integral_flight_shear s (slice f s)).le.trans hbs.2

/-- Fubini and invariance under the characteristic shear. -/
theorem transported_integral (hi : Integrable (transported f) (slab t)) :
    (∫ p, transported f p ∂slab t) = ∫ s in Icc 0 t, total f s := by
  rw [integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall fun s => integral_flight_shear s (slice f s))

/-- Finite mass uniformly on each time slice of a compact interval. -/
structure FiniteSlab (f : Gas) (t M : ℝ) : Prop where
  /-- Finite mass at every time. -/
  integrable : ∀ s ∈ Icc 0 t, Integrable (slice f s) (volume.prod volume)
  /-- The phase integral is uniformly bounded. -/
  bound : ∀ s ∈ Icc 0 t, total f s ≤ M

/-- The time coefficient multiplied by a nonnegative uniformly bounded
mass is integrable. -/
theorem FiniteSlab.product (hi : FiniteSlab h t M) (hb : BorelGas h)
    (hn : ∀ s ∈ Icc 0 t, ∀ x v, 0 ≤ h s x v) (hB : FrequencyBound k R T B) (ht : t ≤ T) :
    IntegrableOn (fun s => B s * total h s) (Icc 0 t) := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  have hI := (hB.integrable.mono_set sub).integrable
  refine (hI.mul_const M).mono' (hI.aestronglyMeasurable.mul
    (total_measurable hb).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hp : 0 ≤ total h s := integral_nonneg fun _ => hn s hs _ _
  have hC := hB.nonneg s (sub hs)
  rw [Real.norm_of_nonneg (mul_nonneg hC hp)]
  exact mul_le_mul_of_nonneg_left (hi.bound s hs) hC

/-- Absolute spacetime integrability and cancellation of the diagonal
collision operator on any compact slab, even across time one. -/
theorem diagonal_cancellation (hf : GasBall k R f) (hi : FiniteSlab f t M)
    (hB : FrequencyBound k R T B) (ht : t ≤ T) :
    Integrable (transported (collisionRhs k f)) (slab t) ∧
      (∫ p, transported (collisionRhs k f) p ∂slab t) = 0 := by
  have hs := sink_measurable k hf.1 hf.1
  have hL : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (slice (sink k f f) s) (volume.prod volume) ∧
      total (sink k f f) s ≤ B s * total f s ∧
      Integrable (slice (gain k f f) s) (volume.prod volume) ∧
      total (gain k f f) s = total (sink k f f) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht) (hB.on_ball hf)] with s hsb h
    obtain ⟨h₁,h₂⟩ := phase_sink_bound hf.1 hf.1 hs (hf.nonneg s) (hf.nonneg s)
      h.loss_integrable h.bound (hi.integrable s hsb)
    exact ⟨h₁,h₂,gain_balance hf h h₁⟩
  have hprod := hi.product hf.1 (fun s _ => hf.nonneg s) hB ht
  have hLI := transported_integrable hs
    (fun s _ => sink_nonneg k (hf.nonneg s) (hf.nonneg s)) hprod
    (hL.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hGI := transported_integrable hf.gain_measurable
    (fun s _ => hf.gain_nonneg s) hprod
    (hL.mono fun _ h => ⟨h.2.2.1,h.2.2.2.le.trans h.2.1⟩)
  have he : transported (collisionRhs k f) =
      transported (gain k f f) - transported (sink k f f) := rfl
  rw [he]
  refine ⟨hGI.sub hLI, ?_⟩
  rw [integral_sub' hGI hLI, transported_integral hGI, transported_integral hLI, sub_eq_zero]
  exact integral_congr_ae (hL.mono fun _ h => h.2.2.2)

/-- The mixed loss term for two unequal inputs pays only the frequency
bound for the first gas and the mass of the second. -/
theorem residual_bound (hf : GasBall k R f) (hb : BorelGas h)
    (hn : ∀ s ∈ Icc 0 t, ∀ x v, 0 ≤ h s x v) (hi : FiniteSlab h t M)
    (ht : t ≤ T) (hB : FrequencyBound k R T B) :
    Integrable (transported (sink k f h)) (slab t) ∧
      (∫ p, transported (sink k f h) p ∂slab t) ≤ ∫ s in Icc 0 t, B s * total h s := by
  have hs := sink_measurable k hf.1 hb
  have hL : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (slice (sink k f h) s) (volume.prod volume) ∧
      total (sink k f h) s ≤ B s * total h s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht) (hB.on_ball hf)] with s hsb h'
    exact phase_sink_bound hf.1 hb hs (hf.nonneg s) (hn s hsb)
      h'.loss_integrable h'.bound (hi.integrable s hsb)
  have hprod := hi.product hb hn hB ht
  have hLI := transported_integrable hs
    (fun s hh => sink_nonneg k (hf.nonneg s) (hn s hh)) hprod hL
  refine ⟨hLI, ?_⟩
  rw [transported_integral hLI]
  have hi' : IntegrableOn (total (sink k f h)) (Icc 0 t) := by
    refine hprod.integrable.mono' (total_measurable hs).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,hL] with s hsb h'
    have hn' : 0 ≤ total (sink k f h) s :=
      integral_nonneg fun _ => sink_nonneg k (hf.nonneg s) (hn s hsb) _ _
    rw [Real.norm_of_nonneg hn']
    exact h'.2
  exact integral_mono_ae hi' hprod (hL.mono fun _ h' => h'.2)

end BoltzmannSoft.Comparison
