module

public import Boltzmann.Data.Povzner.Limit
public import Boltzmann.Data.Spacetime
public import Boltzmann.Angular.Finite
public import Boltzmann.Collision.Carleman
public import Boltzmann.Construction.Fixed
public import Boltzmann.Limit.Propagation
public import Boltzmann.Limit.Words

/-!
# Moment hypotheses from the actual construction

The finite-mass dynamics in §4 are expressed by the Carleman operator. We use
`eq:change` (2.1) and the fixed-kernel absolute estimates to obtain the physical
weak identity needed in §5. The zeroth commuted estimate and pointwise compactness
then supply the full hypotheses of `Povzner.Family`, with one constant for every
external parameter.

The main results are `Regularized.for_moments` and
`UniformPhaseLimit.moment_families`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Povzner

/-- Every continuous profile with the phase envelope is spacetime integrable. -/
theorem WeightedSlab.integrable_openSlab {p : ℝ} {g : Gas}
    (h : WeightedSlab p 0 2 g) (hp : 3 < p) :
    IntegrableOn (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2) openSlab := by
  obtain ⟨B, _, hb⟩ := h.bound
  have hs : openSlab ⊆ Icc (0 : ℝ) 2 ×ˢ (univ : Set (Vel × Vel)) :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hm := (h.continuous.mono hs).aestronglyMeasurable (μ := volume)
    (measurableSet_Ioo.prod MeasurableSet.univ)
  refine ((integrableOn_W_openSlab hp).integrable.const_mul B).mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
  exact (Real.norm_eq_abs _).trans_le (hb _ (Ioo_subset_Icc_self hz.1) _ _)

variable {p γ s : ℝ} {N : Bool}

/-- The regularised Carleman source agrees pointwise with the physical
operator, including on the diagonal of the incoming velocities. -/
theorem Povzner.Slice.collision_eq {j A t : ℝ} {f : Gas}
    (h : Slice p γ j A t (f t)) (μ : Measure ℝ) [IsFiniteMeasure μ] (x v : Vel) :
    regularQ γ μ j 0 f f t x v =
      scatteringIntegral (radialApprox γ j) μ (f t x) (f t x) v := by
  have ht (w : Vel) : |f t x w| ≤ A * bracket w ^ (-p) :=
    (abs_of_nonneg (h.nonneg x w)).trans_le (h.tail x w)
  apply (scatteringIntegral_eq_carleman (measurable_radial _ _) (h.measurable_at x)
    (h.measurable_at x) _).symm
  exact finiteScattering_of_tail h.p_gt h.γ_gt h.γ_le
    (fun _ hr => ⟨radialApprox_nonneg _ h.j_pos hr, radialApprox_le _ h.j_pos hr⟩)
    h.amplitude h.amplitude ht ht v

/-- The regularised dynamics and a chosen uniform envelope imply all
the dynamical assumptions of the moment argument. -/
theorem Regularized.for_moments {A : ℝ} {g : Vel → Vel → ℝ} {f : Gas}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {j : ℝ}
    (h : Regularized p (radialApprox γ j) μ g 2 f) (hp : Parameters p γ s N)
    (hj : 0 < j) (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (hA : 0 ≤ A) (hw : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, |f t x v| ≤ A * W p t x v) :
    Povzner.Regularised p γ j A μ f (regularQ γ μ j 0 f f) := by
  have hK := regularQ_smooth hp.p_gt hp.γ_gt hp.γ_le hj hμ
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : Slice p γ j A t (f t) :=
    ⟨hp.p_gt, hp.γ_gt, hp.γ_le, hj, ht, hA,
      (h.weightedSlab.slice ht).continuous.measurable, h.nonneg t ht,
      fun x v => (le_abs_self _).trans (hw t ht x v)⟩
  refine ⟨hs, ?_, ?_, fun t ht => (hs t (Ioo_subset_Icc_self ht)).collision_eq μ⟩
  · intro y v t ht
    have he := h.phaseStep_eq (by norm_num) hK (fun _ _ _ _ => rfl) le_rfl ht.1 ht.2
    have he' := congrFun (congrFun he (y + t • v)) v
    simpa only [phaseStep, movingFrame, add_sub_cancel_right, zero_smul, add_zero] using he'
  · exact (hK.weighted ⟨le_rfl, by norm_num, le_rfl⟩
      h.weightedSlab h.weightedSlab 0).integrable_openSlab (by linarith [hp.p_gt])

variable {α : Type*} {ε : α → ℝ} {F : α → ℕ → Gas} {G f : α → Gas} {φ : α → ℕ → ℕ}
  {η : ℝ} {D : Gas}

/-- The uniform zeroth-order word bound, weak collision equation and
compactness supply a moment family with the same constant for all ε
and all additional cutoff radii. -/
theorem UniformPhaseLimit.moment_families (h : UniformPhaseLimit p ε F G φ f)
    (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hu : UniformWords p η (fun a : α × ℕ => ε a.1) (fun a => F a.1 a.2) D)
    (he : ∀ a, 0 < ε a) (he' : ∀ a, ε a ≤ 1)
    {J : ℕ → ℕ} (hJ : ∀ i, 0 < J i)
    (hr : ∀ a i, Regularized p (radialApprox γ (J i)) (L.μn (J i)) (G a 0) 2 (F a i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Povzner.Family p γ C (ε a) L.μ (F a ∘ φ a) (f a) := by
  obtain ⟨C, hC, hb⟩ := hu.words []
  refine ⟨C, hC, fun a => ⟨he' a, he a, hC, L.integrable_sq, ?_, (h.converges a).pointwise⟩⟩
  intro i
  let n := J (φ a i)
  have hn : 0 < (n : ℝ) := by exact_mod_cast hJ (φ a i)
  refine ⟨n, L.μn n, regularQ γ (L.μn n) n 0 (F a (φ a i)) (F a (φ a i)),
    inferInstance, L.μn_le n, (hr a (φ a i)).for_moments hp hn (L.ae_mem_n n)
      (mul_nonneg hC (he a).le) ?_⟩
  intro t ht x v
  rw [mul_assoc]
  exact hb (a, φ a i) t ht x v

end Boltzmann
