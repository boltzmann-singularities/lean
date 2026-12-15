module

public import BoltzmannBlowup.Fluid.Regular.Initial

/-!
# Entropy and weighted preparation in phase space

For `sec:regular`, the common pointwise majorants are integrable
against the phase measure and have uniformly small integrals. The
Gaussian second moment identifies the limit of the rescaled initial
entropy with the macroscopic kinetic energy.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Regular

/-- Integral estimates on the prepared density at a single parameter. -/
structure InitialBounds (ε δ : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) : Prop where
  /-- Finite entropy before scaling. -/
  entropy_int : Integrable (fun z : Phase =>
    entropyTerm z.2 (initialDensity ε u ψ a z.1 z.2)) (volume.prod volume)
  /-- The rescaled entropy approximates the macroscopic kinetic energy. -/
  entropy_le : |(ε^2)⁻¹ * entropy (initialDensity ε u ψ a) - (∫ x, ‖u x‖^2) / 2| ≤ δ
  /-- Finite weighted phase integral. -/
  initial_int : Integrable (phaseWeight 2 (initialDeviation ε u ψ a)) (volume.prod volume)
  /-- The linearization error is small. -/
  initial_le : phaseNorm 2 (initialDeviation ε u ψ a) ≤ δ

variable {u : Vel → Vel} {ψ : Vel → ℝ} {R L ε a δ : ℝ}

/-- Continuity of the initial density on phase space. -/
theorem SeedBounds.initial_cont (hs : SeedBounds u ψ R L) (ε a : ℝ) :
    Continuous (Function.uncurry (initialDensity ε u ψ a)) := by
  have hu := hs.continuous
  have hψ := hs.cutoff
  have hm := continuous_M
  unfold Function.uncurry initialDensity corrected Expansion.lead Expansion.C
  fun_prop

private theorem SeedBounds.limit_cont (hs : SeedBounds u ψ R L) :
    Continuous (limitDensity u) := by
  have hu := hs.continuous
  have hm := continuous_M
  unfold limitDensity
  fun_prop

/-- Integrability of the limiting microscopic kinetic energy. -/
theorem SeedBounds.limit_integrable (hs : SeedBounds u ψ R L) :
    Integrable (limitDensity u) (volume.prod volume) :=
  (integrable_seedMajorant R L).mono' hs.limit_cont.aestronglyMeasurable
    (Eventually.of_forall hs.limit_majorant)

/-- Gaussian integration reduces the limiting energy to the macroscopic
kinetic energy, including the factor one half. -/
theorem SeedBounds.limit_integral (hs : SeedBounds u ψ R L) :
    (∫ z, limitDensity u z ∂volume.prod volume) = (∫ x, ‖u x‖^2) / 2 := by
  rw [integral_prod _ hs.limit_integrable,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he (v : Vel) : limitDensity u (x,v) = (⟪v,u x⟫^2 * M v) / 2 := by
    simp only [limitDensity]
    ring
  simp only [he,integral_div,integral_inner_sq_mul_M]

private theorem SeedBounds.initial_integrable (hs : SeedBounds u ψ R L)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : a ∈ parameters ε) :
    Integrable (phaseWeight 2 (initialDeviation ε u ψ a)) (volume.prod volume) := by
  have hc : Continuous (phaseWeight 2 (initialDeviation ε u ψ a)) := by
    have hu := hs.continuous
    have hm := continuous_M
    have hd := hs.initial_cont ε a
    unfold Function.uncurry at hd
    unfold phaseWeight initialDeviation
    simp only [Real.rpow_two,bracket_sq]
    fun_prop
  exact ((integrable_seedMajorant R L).const_mul (20*Real.sqrt ε)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall (hs.initial_majorant hε hε' ha))

private theorem SeedBounds.gap_integrable (hs : SeedBounds u ψ R L)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : a ∈ parameters ε) :
    Integrable (entropyGap ε u ψ a) (volume.prod volume) := by
  have hc : Measurable (entropyGap ε u ψ a) := by
    have hm : Measurable (fun z : Phase => M z.2) := (continuous_M.comp continuous_snd).measurable
    have hd := (hs.initial_cont ε a).measurable
    exact (((hd.mul ((hd.div hm).log)).sub hd).add hm).const_mul ((ε^2)⁻¹) |>.sub
      hs.limit_cont.measurable
  exact ((integrable_seedMajorant R L).const_mul (20*Real.sqrt ε)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall (hs.entropy_majorant hε hε' ha))

/-- Integrability of the unscaled relative entropy of each initial datum. -/
theorem SeedBounds.entropy_integrable (hs : SeedBounds u ψ R L)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : a ∈ parameters ε) :
    Integrable (fun z : Phase => entropyTerm z.2 (initialDensity ε u ψ a z.1 z.2))
      (volume.prod volume) := by
  have hi := ((hs.gap_integrable hε hε' ha).add hs.limit_integrable).const_mul (ε^2)
  exact hi.congr (Eventually.of_forall fun z => by
    simp only [Pi.add_apply,entropyGap,sub_add_cancel,mul_inv_cancel_left₀
      (pow_ne_zero 2 hε.ne')])

/-- A single numerical smallness condition gives both initial estimates. -/
theorem SeedBounds.initial_bounds (hs : SeedBounds u ψ R L)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : a ∈ parameters ε)
    (hsmall : 20 * Real.sqrt ε * (∫ z, seedMajorant R L z ∂volume.prod volume) ≤ δ) :
    InitialBounds ε δ u ψ a := by
  have hi := hs.entropy_integrable hε hε' ha
  have hj := (integrable_seedMajorant R L).const_mul (20*Real.sqrt ε)
  rw [← integral_const_mul] at hsmall
  refine ⟨hi,?_,hs.initial_integrable hε hε' ha,?_⟩
  · have hh := norm_integral_le_of_norm_le (f := entropyGap ε u ψ a) hj
      (Eventually.of_forall (hs.entropy_majorant hε hε' ha))
    unfold entropyGap at hh
    rw [integral_sub (hi.const_mul _) hs.limit_integrable,integral_const_mul,
      hs.limit_integral,Real.norm_eq_abs] at hh
    exact hh.trans hsmall
  · have hh := norm_integral_le_of_norm_le (f := phaseWeight 2 (initialDeviation ε u ψ a)) hj
      (Eventually.of_forall (hs.initial_majorant hε hε' ha))
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans hsmall)

/-- Uniform approximation of both the entropy and the initial fluctuation
for all parameters as the Knudsen number decreases to zero. -/
theorem SeedBounds.eventually_initial (hs : SeedBounds u ψ R L) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ parameters ε, InitialBounds ε δ u ψ a := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let A := ∫ z, seedMajorant R L z ∂volume.prod volume
  have hl : Tendsto (fun ε => 20 * Real.sqrt ε * A) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (ht.sqrt.const_mul 20).mul_const A
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const zero_lt_one,
    hl.eventually_lt_const hδ] with ε hε hε' hh
  exact fun a ha => hs.initial_bounds hε hε'.le ha hh.le

end BoltzmannBlowup.Fluid.Regular
