module

public import BoltzmannBlowup.Fluid.MaxwellEntropy.Estimate
public import BoltzmannBlowup.Fluid.Moments.Logarithm

/-!
# Spatial integrability of the entropy formula

In `sec:conclude`, small Knudsen numbers guarantee positive
temperature and density simultaneously on the whole parameter
interval. The perturbation is compactly supported in x and has
nonnegative relative entropy at every phase point.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

variable {u : Vel → Vel} {ψ : Vel → ℝ} {ε a : ℝ}

/-- Uniform smallness of the density and temperature changes for the exact data. -/
theorem Seed.small_shift (hp : Seed ψ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ Regular.parameters ε, ∀ x, |ε*(a * ψ x)| ≤ 1/2 := by
  obtain ⟨B,hB⟩ := hp.compact.exists_bound_of_continuous hp.smooth.continuous
  have hc : Tendsto (fun ε : ℝ => ε*B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_right (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const B
  filter_upwards [self_mem_nhdsWithin,hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (show Iio (1:ℝ) ∈ 𝓝[>] 0 from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))]
    with ε he hb hε
  have he' : 0 < ε := he
  intro a ha x
  have hk := (abs_le.mpr ha).trans (Real.sqrt_le_one.mpr (le_of_lt hε))
  rw [abs_mul,abs_of_pos he',abs_mul]
  refine (mul_le_mul_of_nonneg_left ?_ he'.le).trans hb.le
  exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans (hB x)

private theorem density_positive (hs : ∀ x, |ε * (a * ψ x)| ≤ 1/2) (x : Vel) :
    0 < 1 - ε * (a * ψ x) ∧ 0 < 1 + ε * (a * ψ x) := by
  obtain ⟨hm,hp⟩ := abs_le.mp (hs x)
  constructor <;> linarith

/-- Joint measurability in phase of the prepared local Maxwellian. -/
theorem initial_measurable (hu : Continuous u) (hp : Continuous ψ) (ε a : ℝ) :
    Measurable (Function.uncurry (initial ε u ψ a)) := by
  have hm := continuous_M.measurable
  unfold Function.uncurry initial maxwell
  fun_prop

/-- The prepared gas agrees with the Maxwellian away from both initial supports. -/
theorem initial_outside {x : Vel} (hu : u x = 0) (hp : ψ x = 0) (ε a : ℝ) (v : Vel) :
    initial ε u ψ a x v = M v := by
  simp [initial,maxwell,hu,hp]

/-- Macroscopic entropy density associated to the exact data. -/
def initialDensityEntropy (ε : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (x : Vel) :=
  entropyDensity (1 - ε * (a * ψ x)) (ε • u x) (1 + ε * (a * ψ x))

/-- The entropy per unit volume is continuous, with compact support in position,
whenever the density and temperature variations are small. -/
theorem initialDensityEntropy_integrable (hu : Continuous u) (hk : HasCompactSupport u)
    (hp : Seed ψ) (hs : ∀ x, |ε * (a * ψ x)| ≤ 1/2) :
    Integrable (initialDensityEntropy ε u ψ a) := by
  have hc := hp.smooth.continuous
  have hn (x : Vel) : 1 - ε * (a * ψ x) ≠ 0 := (density_positive hs x).1.ne'
  have ht (x : Vel) : 1 + ε * (a * ψ x) ≠ 0 := (density_positive hs x).2.ne'
  refine Continuous.integrable_of_hasCompactSupport ?_
    (.of_support_subset_isCompact (hk.isCompact.union hp.compact.isCompact) ?_)
  · unfold initialDensityEntropy entropyDensity
    fun_prop (disch := first | apply hn | apply ht)
  · intro x hx
    by_contra h
    have h₁ : u x = 0 := image_eq_zero_of_notMem_tsupport (not_or.mp h).1
    have h₂ : ψ x = 0 := image_eq_zero_of_notMem_tsupport (not_or.mp h).2
    exact hx (by simp [initialDensityEntropy,entropyDensity,h₁,h₂])

/-- The full phase-space integral is absolutely convergent and equals the
spatial integral of the local entropy formula. -/
theorem initial_entropy_integral (hu : Continuous u) (hk : HasCompactSupport u)
    (hp : Seed ψ) (hs : ∀ x, |ε * (a * ψ x)| ≤ 1/2) :
    Integrable (fun z : Phase => entropyTerm z.2 (initial ε u ψ a z.1 z.2))
      (volume.prod volume) ∧
    entropy (initial ε u ψ a) = ∫ x, initialDensityEntropy ε u ψ a x := by
  have hm := initial_measurable hu hp.smooth.continuous ε a
  have hm' : Measurable (fun z : Phase => M z.2) :=
    continuous_M.measurable.comp measurable_snd
  have hn (x : Vel) := (density_positive hs x).1
  have ht (x : Vel) := (density_positive hs x).2
  have hv (x : Vel) := maxwell_entropy_density (hn x) (ε • u x) (ht x)
  have hpos (x v : Vel) : 0 ≤ entropyTerm v (initial ε u ψ a x v) :=
    Moments.entropyTerm_nonneg v (maxwell_pos (hn x) (ht x) _ v)
  have hi : Integrable (fun z : Phase => entropyTerm z.2 (initial ε u ψ a z.1 z.2))
      (volume.prod volume) := by
    refine (integrable_prod_iff ?_).mpr ⟨.of_forall fun x => (hv x).1,?_⟩
    · exact ((hm.mul (hm.div hm').log).sub hm |>.add hm').aestronglyMeasurable
    · simp_rw [Real.norm_of_nonneg (hpos _ _)]
      exact (initialDensityEntropy_integrable hu hk hp hs).congr
        (.of_forall fun x => (hv x).2.symm)
  refine ⟨hi,?_⟩
  rw [entropy,integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun x => (hv x).2)

end BoltzmannBlowup.Fluid.Thermal
