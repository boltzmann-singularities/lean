module

public import Boltzmann.Construction.RadialControl
public import Boltzmann.Construction.Regular
public import Boltzmann.Fast.Similarity
public import Boltzmann.Data.Moments
public import Boltzmann.Geometry.OrdinaryPointwise
public import Boltzmann.Limit.Kernel

/-!
# A fixed product measure for the regularised integrals

For the fixed-n existence argument in the proof of Proposition 3 (`prop:uniform`)
we translate the partner by v and use a ball sample to represent the azimuth. The
resulting product measure is independent of the phase point. Its single soft
singularity is integrable both locally and against the polynomial tail.

Main declarations
* `Fixed.integrable_majorant`
* `Fixed.integrable_term`
* `Fixed.integral_term`
-/

@[expose] public section
noncomputable section
namespace Boltzmann
namespace Fixed

open MeasureTheory Set Filter Geometry Fast

/-- A relative partner velocity, angle, and ball sample. -/
abbrev Sample := Vel × ℝ × Vel

/-- The angular mass is finite at fixed regularisation. -/
def sampleLaw (μ : Measure ℝ) : Measure Sample := volume.prod (μ.prod ballLaw)

/-- The displacement in translated coordinates. -/
def offset (u : Sample) : Vel :=
  (‖u.1‖ * u.2.1) • tangentDir u.1 u.2.2

/-- Measurability of the displacement in all sampled variables. -/
theorem measurable_offset : Measurable offset := by
  have hp : Measurable (fun u : Sample => (u.1, u.2.2)) := by fun_prop
  have he := measurable_tangentDir.comp hp
  have hρ : Measurable (fun u : Sample => ‖u.1‖ * u.2.1) := by fun_prop
  exact hρ.smul he

/-- The complete integrand, including the gain-minus-loss subtraction. -/
def term (a : ℝ → ℝ) (g h : Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  g (v + u.1) * (gainFactor a ‖u.1‖ u.2.1 * h (v + offset u) - a ‖u.1‖ * h v)

/-- Majorant for the relative singularity with a translated polynomial tail. -/
def majorant (p γ : ℝ) (u : Sample) : ℝ := ‖u.1‖ ^ γ * bracket u.1 ^ (-p)

variable {p γ K R C D t : ℝ} {μ : Measure ℝ} {a : ℝ → ℝ} {g h : Vel → ℝ} {v : Vel}

/-- Positivity of the majorant. -/
theorem majorant_nonneg (p γ : ℝ) (u : Sample) : 0 ≤ majorant p γ u :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (bracket_pos _).le _)

/-- Integrability at fixed cutoff, for every soft exponent. -/
theorem integrable_majorant (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 0)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (majorant p γ) (sampleLaw μ) := by
  have hb : Integrable (fun w : Vel => ‖w‖ ^ γ * bracket w ^ (-p)) := by
    apply ((integrable_localKernel hl).add (integrable_bracket_rpow_neg hp)).mono'
      (by unfold bracket; fun_prop)
    filter_upwards with w
    have hw := bracket_pos w
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    by_cases h : ‖w‖ < 1
    · have he : w ∈ Metric.ball (0 : Vel) 1 := by simpa using h
      rw [localKernel, indicator_of_mem he]
      exact (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith))).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt h) hu)).trans
        (le_add_of_nonneg_left (localKernel_nonneg _ _))
  have hc : Integrable (fun _ => (1 : ℝ)) (μ.prod ballLaw) := integrable_const _
  unfold sampleLaw majorant
  simpa only [mul_one] using hb.mul_prod hc

/-- A property of the angular law holds almost everywhere on the product. -/
theorem ae_angle (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ u ∂sampleLaw μ, u.2.1 ∈ Ioc (0 : ℝ) 1 := by
  have h : ∀ᵐ u ∂μ.prod ballLaw, u.1 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae hμ
  exact Measure.quasiMeasurePreserving_snd.ae h

/-- Joint measurability after translating the partner. -/
theorem measurable_term (ha : Measurable a) (hg : Measurable g) (hh : Measurable h)
    (v : Vel) : Measurable (term a g h v) := by
  have ho := measurable_offset
  unfold term gainFactor
  fun_prop

/-- Velocity tail control used locally for continuity and differentiation. -/
structure Tail (p C : ℝ) (g : Vel → ℝ) : Prop where
  /-- The controlling constant is nonnegative. -/
  nonneg : 0 ≤ C
  /-- The order-p decay. -/
  bound : ∀ v, |g v| ≤ C * bracket v ^ (-p)

/-- Dropping the spatial factor of W. -/
theorem tail_of_slice {f : Gas} (hp : 0 ≤ p) (hC : 0 ≤ C) (hb : SliceBound p t C f)
    (x : Vel) : Tail p C (f t x) :=
  ⟨hC, fun v => (hb x v).trans (mul_le_mul_of_nonneg_left (W_le_tail hp t x v) hC)⟩

/-- The tail also controls the global sup norm. -/
theorem Tail.le (hg : Tail p C g) (hp : 0 ≤ p) (v : Vel) : |g v| ≤ C :=
  (hg.bound v).trans (mul_le_of_le_one_right hg.nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (neg_nonpos.mpr hp)))

/-- Moving the centre of an inverse bracket through a bounded displacement. -/
theorem shift_tail (hp : 0 ≤ p) (hv : ‖v‖ ≤ R) (w : Vel) :
    bracket (v+w) ^ (-p) ≤ (1+R) ^ p * bracket w ^ (-p) := by
  have hR := (norm_nonneg _).trans hv
  apply inverse_bracket hp (by positivity)
  have hb := bracket_sub w v
  rw [add_comm w v] at hb
  calc
    bracket w ≤ bracket (v+w) + ‖v‖ := hb
    _ ≤ bracket (v+w) + R * bracket (v+w) :=
      add_le_add_right (hv.trans (le_mul_of_one_le_right hR (one_le_bracket _))) _
    _ = _ := by ring

/-- The unweighted pointwise bound used in all regularised product integrals. -/
theorem term_le (hp : 0 ≤ p) (ha : RadialControl a γ K) (hg : Tail p C g) (hh : Tail p D h)
    (hv : ‖v‖ ≤ R) {u : Sample} (hu : u.2.1 ∈ Ioc (0 : ℝ) 1) :
    |term a g h v u| ≤ 3 * K * C * D * (1+R) ^ p * majorant p γ u := by
  have hK := ha.nonneg
  have hC := hg.nonneg
  have hD := hh.nonneg
  have hR := (norm_nonneg _).trans hv
  have hU := bracket_pos u.1
  have hg' := (hg.bound (v+u.1)).trans (mul_le_mul_of_nonneg_left (shift_tail hp hv u.1) hC)
  have h₁ := mul_le_mul (ha.gain (norm_nonneg u.1) hu) (hh.le hp (v + offset u))
    (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (ha.loss (norm_nonneg u.1)) (hh.le hp v) (abs_nonneg _) (by positivity)
  rw [term, abs_mul]
  rw [← abs_mul] at h₁ h₂
  refine (mul_le_mul hg' ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  rw [majorant]
  ring

/-- Finite-cutoff integrability of the full product integrand. -/
theorem integrable_term (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 0)
    [IsFiniteMeasure μ] (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (ha : RadialControl a γ K)
    (hg : Tail p C g) (hh : Tail p D h) (mg : Measurable g) (mh : Measurable h)
    (v : Vel) : Integrable (term a g h v) (sampleLaw μ) := by
  refine ((integrable_majorant hp hl hu μ).const_mul (3*K*C*D*(1+‖v‖)^p)).mono'
    (measurable_term ha.measurable mg mh v).aestronglyMeasurable ?_
  filter_upwards [ae_angle hμ] with u hu
  exact term_le (by linarith) ha hg hh (le_refl ‖v‖) hu

/-- The fixed-product integral is the operator in the original convention.
The inner Bochner integral is justified on almost every angular fibre. -/
theorem integral_term [IsFiniteMeasure μ] (hh : Continuous h)
    (hi : Integrable (term a g h v) (sampleLaw μ)) :
    (∫ u, term a g h v u ∂sampleLaw μ) = carleman a μ g h v := by
  unfold sampleLaw at hi ⊢
  rw [integral_prod _ hi, carleman_shift]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with w hw
  rw [integral_prod _ hw, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw.prod_right_ae] with ρ hρ
  have he : (∫ ξ, h (v + (‖w‖ * ρ) • ξ) ∂azimuth w) =
      ∫ y, h (v + (‖w‖ * ρ) • tangentDir w y) ∂ballLaw :=
    integral_map (measurable_tangentDir_left w).aemeasurable
      (hh.comp (show Continuous (fun ξ => v + (‖w‖ * ρ) • ξ) by fun_prop)).aestronglyMeasurable
  have hh' : Integrable (fun y => h (v + (‖w‖ * ρ) • tangentDir w y)) ballLaw := by
    have hm : Measurable (fun y => v + (‖w‖ * ρ) • tangentDir w y) :=
      by have ht := measurable_tangentDir_left w; fun_prop
    have hc : Continuous (fun ξ => h (v + (‖w‖ * ρ) • ξ)) := by fun_prop
    obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Vel) 1).exists_bound_of_continuousOn hc.continuousOn
    refine (integrable_const M).mono' (hh.measurable.comp hm).aestronglyMeasurable ?_
    have ha := (ae_map_iff (measurable_tangentDir_left w).aemeasurable
      (show MeasurableSet {ξ : Vel | ‖ξ‖ = 1 ∧ _} from ?_)).mp (ae_azimuth w)
    · filter_upwards [ha] with y hy
      exact hM _ (by simpa using hy.1)
    · exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const)
  simp only [term, offset, he]
  rw [integral_const_mul, integral_sub (hh'.const_mul _) (integrable_const _),
    integral_const_mul, integral_const]
  simp [gainFactor]

end Fixed
end Boltzmann
