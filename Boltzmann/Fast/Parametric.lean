module

public import Boltzmann.Fast.Kernel

/-!
# Continuity and first derivatives under the limiting integral

For the mixed regularity in §5, the common changes of variables reduce
all the differentiations (time, translation, scaling and rotation)
to a single parameter on the two input profiles. In particular the
parameter does not affect the singular kernel or the azimuthal law.

Section 5 (`sec:limit`). See `Fast.Path.hasDerivAt_slow` and `Fast.hasDerivAt_pair`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open MeasureTheory Set Filter Topology Angular

variable {p γ s q M M' D D' : ℝ} {N : Bool}
variable (L : AngularLaw s N)

/-- Removing the auxiliary spatial variable in the angular integral. -/
theorem slow_extend (γ : ℝ) (μ : Measure ℝ) (g : Vel → ℝ) (v : Vel) (r : ℝ) (e : Vel) :
    slow γ μ g v r e = ∫ ρ, increment γ (extend g) (0, v) r e ρ ∂μ :=
  slow_eq γ μ (extend g) (0, v) r e

/-- Discard decay in a velocity jet. -/
theorem VelocityJet.bounded {h : Vel → ℝ} (hh : VelocityJet q M h) (hq : 0 ≤ q) (v : Vel) :
    ‖h v‖ ≤ M :=
  (hh.value v).trans (mul_le_of_le_one_right hh.nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (neg_nonpos.mpr hq)))

section Continuity

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
variable {f g : ι → Vel → ℝ} {f₀ g₀ : Vel → ℝ}

/-- Dominated convergence in the azimuthal probability average. -/
theorem tendsto_average (hq : 0 ≤ q)
    (hg : ∀ᶠ i in l, VelocityJet q M (g i))
    (hl : ∀ w, Tendsto (fun i => g i w) l (𝓝 (g₀ w)))
    (z : Vel × Vel) (a : ℝ) (e : Vel) :
    Tendsto (fun i => average (extend (g i)) z a e) l (𝓝 (average (extend g₀) z a e)) := by
  unfold Angular.average
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrable_const _) (Eventually.of_forall fun _ => hl _)
  · filter_upwards [hg] with i hi
    exact (integrable_average (hi.smooth.continuous.comp continuous_snd) _ _ _).aestronglyMeasurable
  · filter_upwards [hg] with i hi
    exact Eventually.of_forall fun _ => hi.bounded hq _

/-- Dominated convergence in the singular angular integral. -/
theorem tendsto_slow (hp : Parameters p γ s N) (hq : 0 ≤ q)
    (hg : ∀ᶠ i in l, VelocityJet q M (g i))
    (hl : ∀ w, Tendsto (fun i => g i w) l (𝓝 (g₀ w)))
    (v : Vel) {r : ℝ} (hr : 0 ≤ r) (e : Vel) :
    Tendsto (fun i => slow γ L.μ (g i) v r e) l (𝓝 (slow γ L.μ g₀ v r e)) := by
  simp only [slow_extend]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((L.integrable_cost r).const_mul (8 * M)) ?_
  · filter_upwards [hg] with i hi
    exact (measurable_increment (hi.smooth.continuous.comp continuous_snd) _ _ _ _).aestronglyMeasurable
  · filter_upwards [hg] with i hi
    exact L.ae_mem.mono fun _ hρ => norm_increment_le (hi.localBound hq _ r)
      hp.γ_gt hp.γ_le hr hρ _
  · exact Eventually.of_forall fun ρ =>
      (tendsto_const_nhds.smul (tendsto_average hq hg hl (0, v) (r * ρ) e)).sub (hl v)

/-- Dominated convergence in the collision operator at fixed origin. -/
theorem tendsto_pair (hp : Parameters p γ s N)
    (hf : ∀ᶠ i in l, VelocityJet (residue p γ s) M (f i))
    (hg : ∀ᶠ i in l, VelocityJet (residue p γ s) D (g i))
    (hfl : ∀ w, Tendsto (fun i => f i w) l (𝓝 (f₀ w)))
    (hgl : ∀ w, Tendsto (fun i => g i w) l (𝓝 (g₀ w))) :
    Tendsto (fun i => collision γ L.μ (f i) (g i) 0) l (𝓝 (collision γ L.μ f₀ g₀ 0)) := by
  obtain ⟨B, _, hB⟩ := L.cost_bound
  simp only [← integral_integrand]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((integrable_kernel hp).const_mul (M * (8 * D * B))) ?_
  · filter_upwards [hf, hg] with i hi hj
    exact (integrable_pair L hp hi hj).aestronglyMeasurable
  · filter_upwards [hf, hg] with i hi hj
    exact Eventually.of_forall (integrand_le_kernel L hp hi hj hB)
  · exact Eventually.of_forall fun z => (tendsto_const_nhds.mul (hfl z)).mul
      (tendsto_slow L hp (residue_pos hp).le hg hgl _ (norm_nonneg _) _)

end Continuity

section Derivative

variable {I : Set ℝ} {t : ℝ} {f g f' g' : ℝ → Vel → ℝ}

/-- A differentiable family of profiles with uniform bounds on both jets. -/
structure Path (q M M' : ℝ) (I : Set ℝ) (f f' : ℝ → Vel → ℝ) : Prop where
  /-- Uniform estimates on the profiles. -/
  jet : ∀ t ∈ I, VelocityJet q M (f t)
  /-- Uniform estimates on the parameter derivatives. -/
  deriv : ∀ t ∈ I, VelocityJet q M' (f' t)
  /-- At each velocity the derivative with respect to the parameter exists. -/
  hasDeriv : ∀ t ∈ I, ∀ v, HasDerivAt (fun b => f b v) (f' t v) t

/-- Pass a derivative through the azimuthal average. -/
theorem Path.hasDerivAt_average (hg : Path q M M' I g g') (hq : 0 ≤ q)
    (hI : IsOpen I) (ht : t ∈ I) (z : Vel × Vel) (b : ℝ) (e : Vel) :
    HasDerivAt (fun a => average (extend (g a)) z b e) (average (extend (g' t)) z b e) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := azimuth e)
    (F := fun a ω => extend (g a) (z + jump b ω))
    (F' := fun a ω => extend (g' a) (z + jump b ω))
    (hI.mem_nhds ht) ?_ (integrable_average
      ((hg.jet t ht).smooth.continuous.comp continuous_snd) z b e)
    (integrable_average ((hg.deriv t ht).smooth.continuous.comp continuous_snd)
      z b e).aestronglyMeasurable ?_ (integrable_const M') ?_).2
  · filter_upwards [hI.mem_nhds ht] with a ha
    exact (integrable_average ((hg.jet a ha).smooth.continuous.comp continuous_snd)
      z b e).aestronglyMeasurable
  · exact Eventually.of_forall fun _ a ha => (hg.deriv a ha).bounded hq _
  · exact Eventually.of_forall fun _ a ha => hg.hasDeriv a ha _

/-- Pass a derivative through the singular angular law. -/
theorem Path.hasDerivAt_slow (hp : Parameters p γ s N) (hg : Path q M M' I g g') (hq : 0 ≤ q)
    (hI : IsOpen I) (ht : t ∈ I) (v : Vel) {r : ℝ} (hr : 0 ≤ r) (e : Vel) :
    HasDerivAt (fun a => slow γ L.μ (g a) v r e) (slow γ L.μ (g' t) v r e) t := by
  simp only [slow_extend]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a => increment γ (extend (g a)) (0, v) r e)
    (F' := fun a => increment γ (extend (g' a)) (0, v) r e)
    (hI.mem_nhds ht) ?_ (integrable_increment L ((hg.jet t ht).localBound hq _ r)
      hp.γ_gt hp.γ_le hr e)
    (measurable_increment ((hg.deriv t ht).smooth.continuous.comp continuous_snd)
      _ _ _ _).aestronglyMeasurable ?_
    ((L.integrable_cost r).const_mul (8 * M')) ?_).2
  · filter_upwards [hI.mem_nhds ht] with a ha
    exact (measurable_increment ((hg.jet a ha).smooth.continuous.comp continuous_snd)
      _ _ _ _).aestronglyMeasurable
  · filter_upwards [L.ae_mem] with ρ hρ a ha
    exact norm_increment_le ((hg.deriv a ha).localBound hq _ r)
      hp.γ_gt hp.γ_le hr hρ e
  · exact Eventually.of_forall fun ρ a ha =>
      ((hg.hasDerivAt_average hq hI ha (0, v) (r * ρ) e).const_smul (jacobian γ ρ)).sub
        (hg.hasDeriv a ha v)

/-- The common differentiation formula at the translated velocity origin. -/
theorem hasDerivAt_pair (hp : Parameters p γ s N)
    (hf : Path (residue p γ s) M M' I f f') (hg : Path (residue p γ s) D D' I g g')
    (hI : IsOpen I) (ht : t ∈ I) :
    HasDerivAt (fun a => collision γ L.μ (f a) (g a) 0)
      (collision γ L.μ (f' t) (g t) 0 + collision γ L.μ (f t) (g' t) 0) t := by
  have h₁ (a) (ha : a ∈ I) := integrable_pair L hp (hf.deriv a ha) (hg.jet a ha)
  have h₂ (a) (ha : a ∈ I) := integrable_pair L hp (hf.jet a ha) (hg.deriv a ha)
  simp only [← integral_integrand]
  rw [← integral_add (h₁ t ht) (h₂ t ht)]
  obtain ⟨B, _, hB⟩ := L.cost_bound
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a => integrand γ L.μ (f a) (g a) 0)
    (F' := fun a z =>
      integrand γ L.μ (f' a) (g a) 0 z + integrand γ L.μ (f a) (g' a) 0 z)
    (hI.mem_nhds ht) ?_ (integrable_pair L hp (hf.jet t ht) (hg.jet t ht))
    ((h₁ t ht).add (h₂ t ht)).aestronglyMeasurable ?_
    (((integrable_kernel hp).const_mul (M' * (8 * D * B))).add
      ((integrable_kernel hp).const_mul (M * (8 * D' * B)))) ?_).2
  · filter_upwards [hI.mem_nhds ht] with a ha
    exact (integrable_pair L hp (hf.jet a ha) (hg.jet a ha)).aestronglyMeasurable
  · exact Eventually.of_forall fun z a ha => (norm_add_le _ _).trans (add_le_add
      (integrand_le_kernel L hp (hf.deriv a ha) (hg.jet a ha) hB z)
      (integrand_le_kernel L hp (hf.jet a ha) (hg.deriv a ha) hB z))
  · exact Eventually.of_forall fun z a ha =>
      ((hf.hasDeriv a ha z).const_mul (‖z - 0‖ ^ γ)).mul
        (hg.hasDerivAt_slow L hp (residue_pos hp).le hI ha 0 (norm_nonneg _) _)

end Derivative
end Boltzmann.Fast
