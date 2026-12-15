module

public import BoltzmannBlowup.Fluid.Spectral.Kernel
public import BoltzmannBlowup.Fluid.Spectral.Density
public import BoltzmannBlowup.Fluid.Spectral.Tensor
public import BoltzmannBlowup.Fluid.Spectral.Form
public import BoltzmannBlowup.Fluid.Regular.Gamma

/-!
# The localised mixed collision product is compact

For the spectral estimate of Remark 4 after `sec:conclude`, write
the mixed form on the cutoff region as an L² kernel acting on a
tensor square. Weak convergence in the unit ball gives convergence
of this localised form.
The main declarations are `localized_kernel` and `localized_limit`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Energy (collisionVolume afterPair after_preserving)

/-- A cutoff in the incoming velocity and the relative speed. -/
def region (A D : ℝ) : Set (Vel × CollisionSpace) :=
  {p | ‖p.1‖ ≤ A ∧ ‖p.1 - p.2.1‖ ≤ D}

/-- Measurability of the cutoff. -/
theorem region_meas (A D : ℝ) : MeasurableSet (region A D) := by
  change MeasurableSet ({p : Vel × CollisionSpace | ‖p.1‖ ≤ A} ∩ {p | ‖p.1 - p.2.1‖ ≤ D})
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

/-- The mixed term on the cutoff region. -/
def localized (A D : ℝ) (f : Vel → ℝ) :=
  ∫ p, (region A D).indicator (fun p => incoming f p * outgoing f p) p ∂collisionVolume

/-- The incoming first particle and the outgoing partner. -/
private def pair (p : Vel × CollisionSpace) : Vel × Vel := (p.1,(afterPair p).2)

/-- Product of the two remaining Maxwellian factors on the cutoff region. -/
private def weight (A D : ℝ) :=
  (region A D).indicator (fun p => sqrtM p.2.1 * sqrtM (afterPair p).1)

private theorem weight_meas (A D : ℝ) : Measurable (weight A D) :=
  ((continuous_sqrtM.measurable.comp (measurable_fst.comp measurable_snd)).mul
    (continuous_sqrtM.measurable.comp (measurable_fst.comp after_preserving.measurable))).indicator
      (region_meas A D)

private theorem weight_nonneg (A D : ℝ) (p : Vel × CollisionSpace) : 0 ≤ weight A D p :=
  indicator_nonneg (fun _ _ => mul_nonneg (sqrtM_pos _).le (sqrtM_pos _).le) _

private theorem weight_bound {B : ℝ} (hB : 0 < B) (hb : ∀ v, |sqrtM v| ≤ B)
    (A D : ℝ) (p : Vel × CollisionSpace) :
    weight A D p ≤ if ‖p.1‖ ≤ A ∧ ‖p.1 - p.2.1‖ ≤ D then B * B else 0 := by
  by_cases h : ‖p.1‖ ≤ A ∧ ‖p.1 - p.2.1‖ ≤ D
  · simp only [weight,region,Set.indicator,mem_ofPred_eq,h]
    exact mul_le_mul ((le_abs_self _).trans (hb _)) ((le_abs_self _).trans (hb _))
      (sqrtM_pos _).le hB.le
  · simp [weight,region,indicator,h]

/-- Representation by a single square-integrable kernel independent
of the velocity functions. -/
theorem localized_kernel (A : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ k : Vel × Vel → ℝ, Measurable k ∧ MemLp k 2 (volume.prod volume) ∧
      ∀ f : Vel → ℝ, Measurable f →
        localized A D f = ∫ q, k q * (f q.1 * f q.2) ∂volume.prod volume := by
  obtain ⟨B,hB,hb⟩ := Regular.sqrtM_bound
  have hp : Measurable pair :=
    measurable_fst.prodMk (measurable_snd.comp after_preserving.measurable)
  obtain ⟨k,mk,hk,he⟩ := density (μ := collisionVolume) hp (weight_meas A D) (weight_nonneg A D)
    (majorant_l2 A (B * B) hD) (majorant_nonneg A hD (by positivity))
    (majorant_bound A D (by positivity) (weight_meas A D) (weight_bound hB hb A D))
  refine ⟨k,mk,hk,fun f hm => ?_⟩
  refine Eq.trans ?_ (he _ ((hm.comp measurable_fst).mul (hm.comp measurable_snd)))
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [weight,indicator,pair,incoming,outgoing]
  split <;> ring

/-- Weak continuity under the two cutoffs. -/
theorem localized_limit {F : ℕ → Vel → ℝ} {f : Vel → ℝ}
    (hn : ∀ n, Measurable (F n)) (hm : Measurable f)
    (hw : LerayEntropy.Weak volume F f) (hb : ∀ n, (∫ v, F n v ^ 2) ≤ 1)
    (hf : (∫ v, f v ^ 2) ≤ 1) (A : ℝ) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun n => localized A D (F n)) atTop (𝓝 (localized A D f)) := by
  obtain ⟨k,mk,hk,he⟩ := localized_kernel A hD
  rw [he f hm]
  exact (tensor_converges hn hm hw hb hf mk hk).congr' (Eventually.of_forall fun n =>
    (he _ (hn n)).symm)

end BoltzmannBlowup.Fluid.Spectral
