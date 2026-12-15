module

public import BoltzmannBlowup.Fluid.Advection.Main
public import BoltzmannBlowup.Fluid.HeatPositive.Main
public import BoltzmannBlowup.Fluid.Thermal.Bounds

/-!
# The thermal family on the longer regular interval

The background for `sec:regular` uses the prescribed compact seed and the
transported heat solution. The right neighbourhood of zero can depend on
the rescaled fluid solution. Both inequalities needed in the intermediate
value argument of `sec:conclude` are strict.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular

variable {T S ε C a δ : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ} {ψ : Vel → ℝ} {G : ℝ → Gas}

/-- The seed and fluid velocity give a common spatial support for the
initial perturbations of this family. -/
theorem Prepared.support (h : Prepared ε S C U θ G) (hu : HasCompactSupport (U 0))
    (hp : Seed (θ 0)) :
    ∃ R > (0:ℝ), ∀ a ∈ parameters ε, ∀ x v, R ≤ ‖x‖ → G a 0 x v = M v := by
  obtain ⟨r,hr⟩ := (hu.isCompact.union hp.compact.isCompact).isBounded.subset_closedBall 0
  refine ⟨|r|+1,by positivity,fun a ha x v hx => ?_⟩
  have hn : x ∉ tsupport (U 0) ∪ tsupport (θ 0) := by
    intro hm
    have hxr := hr hm
    rw [Metric.mem_closedBall,dist_zero_right] at hxr
    linarith only [hx,hxr,le_abs_self r]
  rw [h.initial_eq a ha]
  exact initial_outside (image_eq_zero_of_notMem_tsupport (not_or.mp hn).1)
    (image_eq_zero_of_notMem_tsupport (not_or.mp hn).2) ε a v

private theorem small_errors (C L : ℝ) (hδ : 0 < δ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (2*C+1) * Real.sqrt ε < m/4 ∧ C * ε ≤ δ ∧
      ε * (C * ε) + ε * (Real.sqrt ε * L) ≤ δ ∧
      C * (ε + ε * Real.sqrt ε) ≤ δ ∧ C * (ε + Real.sqrt ε) ≤ δ := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using he.sqrt
  have h₁ := hs.const_mul (2*C+1)
  have h₂ := he.const_mul C
  have h₃ := (he.mul h₂).add (he.mul (hs.mul_const L))
  have h₄ := (he.add (he.mul hs)).const_mul C
  have h₅ := (he.add hs).const_mul C
  simp only [mul_zero, zero_mul, zero_add] at h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₁.eventually_lt_const (show 0 < m/4 by positivity), h₂.eventually_lt_const hδ,
    h₃.eventually_lt_const hδ, h₄.eventually_lt_const hδ, h₅.eventually_lt_const hδ]
    with ε h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂.le,h₃.le,h₄.le,h₅.le⟩

/-- The thermal background with the velocity-integral bound on the same family.
The constant is chosen before the Knudsen number. -/
theorem background_near (hT : 0 < T) (hS : T < S) (hu : HydroSolution S U p)
    (hp : Seed ψ) (hδ : 0 < δ) :
    ∃ θ, Heat S U θ ∧ θ 0 = ψ ∧ 0 < θ T 0 ∧
      ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G,
        Prepared ε S C U θ G ∧ (2*C+1) * Real.sqrt ε < θ T 0 / 4 ∧ Background ε T S δ U G ∧
        Near ε S C G := by
  have hs := hT.trans hS
  obtain ⟨θ,hh,hψ⟩ := heat_exists hs hu hp
  subst ψ
  have hm := hh.positive hs hu hp T ⟨hT,hS.le⟩ 0
  obtain ⟨C,hC,hc⟩ := approximate_near hs hu hh hp
  obtain ⟨L,hL,hl⟩ := hh.bounds []
  refine ⟨θ,hh,rfl,hm,C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,hc,small_errors C L hδ hm] with ε he hg hsmall
  have hε : 0 < ε := he
  obtain ⟨P,hP,hnear⟩ := hg
  obtain ⟨hm',hj,hr,hH,hi⟩ := hsmall
  have hsign : C * Real.sqrt ε < θ T 0 := by
    linarith only [hm',hm, Real.sqrt_pos.mpr hε]
  obtain ⟨ha,hb⟩ := hP.straddle hε ⟨hT.le,hS.le⟩ hsign
  refine ⟨P,hP,hm',?_,hnear⟩
  refine ⟨hP.toRegularGas.toRegularFamily,hP.support hu.compact hp,?_,?_,?_,ha,hb⟩
  · intro a ha
    have h : |a| ≤ Real.sqrt ε := abs_le.mpr ha
    have h₂ : a^2 ≤ ε := by
      simpa only [sq_abs, Real.sq_sqrt hε.le] using pow_le_pow_left₀ (abs_nonneg _) h 2
    exact ⟨(hP.entropy_bound a ha).1, (hP.entropy_bound a ha).2.trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₂
        (mul_le_mul_of_nonneg_left h hε.le)) hC.le).trans hH)⟩
  · intro a ha
    exact ⟨(hP.deviation a ha).1, (hP.deviation a ha).2.trans
      ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (abs_le.mpr ha)) hC.le).trans hi)⟩
  · intro a ha t ht x
    obtain ⟨hf,hg⟩ := hP.bounds hε ha ht x
    refine ⟨le_trans ?_ hr,hf.trans hj⟩
    have hw : |ε * (a * θ t x)| ≤ ε * (Real.sqrt ε * L) := by
      rw [abs_mul, abs_of_pos hε, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (abs_le.mpr ha) ((hl _ ht).1 x) (abs_nonneg _) (Real.sqrt_nonneg _)) hε.le
    rw [abs_le] at hg hw ⊢
    constructor <;> linarith only [hg.1,hg.2,hw.1,hw.2]

/-- Section 2 and the smallness requirements of §6. The seed is chosen
before fixing the flow, and the density signs are uniform in ε. -/
theorem background (hT : 0 < T) (hS : T < S) (hu : HydroSolution S U p)
    (hp : Seed ψ) (hδ : 0 < δ) :
    ∃ θ, Heat S U θ ∧ θ 0 = ψ ∧ 0 < θ T 0 ∧
      ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G,
        Prepared ε S C U θ G ∧ (2*C+1) * Real.sqrt ε < θ T 0 / 4 ∧ Background ε T S δ U G := by
  obtain ⟨θ,hh,hψ,hm,C,hC,hc⟩ := background_near hT hS hu hp hδ
  refine ⟨θ,hh,hψ,hm,C,hC,?_⟩
  filter_upwards [hc] with ε hε
  obtain ⟨G,hg,h₀,hb,_⟩ := hε
  exact ⟨G,hg,h₀,hb⟩

end BoltzmannBlowup.Fluid.Thermal
