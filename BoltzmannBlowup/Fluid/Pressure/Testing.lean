module

public import BoltzmannBlowup.Fluid.Pressure.Coordinates
public import BoltzmannBlowup.Fluid.Pressure.Plancherel

/-!
# Compact testing for the pressure argument

For `sec:regular`, only derivatives on compact subsets of the open time interval
are used when testing the classical equation `eq:NS`. In particular
we can move derivatives away from an unnormalised pressure without
any integrability or growth assumption on that pressure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

/-- Smooth compactly supported spatial test function. -/
structure Test (φ : Vel → ℝ) : Prop where
  /-- Spatial smoothness. -/
  smooth : ContDiff ℝ ∞ φ
  /-- Compact support. -/
  compact : HasCompactSupport φ

/-- Pairing of a scalar field with a test function. -/
def pair (u φ : Vel → ℝ) : ℝ := ∫ x, u x * φ x

variable {u v φ : Vel → ℝ} {S t : ℝ} {f : Scalar}

/-- Smooth compact tests separate continuous functions. -/
theorem pair_ext (hu : Continuous u) (hv : Continuous v)
    (h : ∀ φ, Test φ → pair u φ = pair v φ) : u = v := by
  apply (hu.ae_eq_iff_eq volume hv).mp
  apply ae_eq_of_integral_contDiff_smul_eq hu.locallyIntegrable hv.locallyIntegrable
  intro φ hs hc
  simp_rw [smul_eq_mul, mul_comm (φ _)]
  exact h φ ⟨hs, hc⟩

namespace Test

/-- Every partial derivative is a test function. -/
theorem coord (h : Test φ) (i : Idx) : Test (D i φ) :=
  ⟨smooth_D h.smooth i, h.compact.fderiv_apply ℝ (axis i)⟩

/-- Absolute integrability of a test. -/
theorem int (h : Test φ) : Integrable φ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

/-- Test pairings are integrable for any continuous spatial function. -/
theorem integrable (h : Test φ) (hu : Continuous u) :
    Integrable (fun x => u x * φ x) :=
  (hu.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left

/-- Subtract test pairings. -/
theorem sub (h : Test φ) (hu : Continuous u) (hv : Continuous v) :
    pair (u - v) φ = pair u φ - pair v φ := by
  simp only [pair, Pi.sub_apply, sub_mul]
  exact integral_sub (h.integrable hu) (h.integrable hv)

/-- Move one derivative onto a test. -/
theorem ibp (h : Test φ) (hu : Differentiable ℝ u) (i : Idx)
    (hi : Continuous (D i u)) : pair u (D i φ) = -pair (D i u) φ :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := u) (g := φ) (v := axis i)
    (h.integrable hi) ((h.coord i).integrable hu.continuous) (h.integrable hu.continuous)
    (fun x _ => hu x) (fun x _ => h.smooth.differentiable (by simp) x)

/-- Mixed derivatives commute on the test, so the gradient of any
differentiable pressure with continuous partials has zero curl. -/
theorem curl (h : Test φ) (hu : Differentiable ℝ u)
    (hc : ∀ i, Continuous (D i u)) (i j : Idx) :
    pair (D i u) (D j φ) = pair (D j u) (D i φ) := by
  have h₁ := (h.coord j).ibp hu i (hc i)
  have h₂ := (h.coord i).ibp hu j (hc j)
  rw [D_comm h.smooth] at h₁
  exact neg_injective (h₁.symm.trans h₂)

/-- Pairing with a Sobolev path is continuous, also at the endpoints. -/
theorem cont (h : Test φ) (hf : SobolevSlab S f) :
    ContinuousOn (fun s => pair (f s) φ) (Icc 0 S) := by
  obtain ⟨B, _, hb⟩ := hf.bounded
  refine continuousOn_of_dominated (F := fun s x => f s x * φ x)
    (fun s hs => (h.integrable (hf.smooth s hs).continuous).aestronglyMeasurable)
    ?_ (h.int.norm.const_mul B) (ae_of_all _ fun x =>
      (time_cont hf x).mul continuousOn_const)
  intro s hs
  refine ae_of_all _ fun x => ?_
  rw [norm_mul, Real.norm_eq_abs (f s x)]
  exact mul_le_mul_of_nonneg_right (hb s hs x) (norm_nonneg _)

/-- Pairing commutes with integrating a Sobolev path in time. -/
theorem pair_primitive (h : Test φ) (hf : SobolevSlab S f) (ht : t ∈ Icc 0 S) :
    pair (primitive f t) φ = ∫ s in Icc 0 t, pair (f s) φ := by
  obtain ⟨B, _, hb⟩ := hf.bounded
  have hi : Integrable (Function.uncurry fun s x => f s x * φ x) (slab t) := by
    refine integrable_slab (B := ∫ x, B * ‖φ x‖)
      (measurable_slab (hf.joint.mul (h.smooth.continuous.comp continuous_snd).continuousOn) ht)
      (fun s hs => ?_)
    have hs' : s ∈ Icc 0 S := ⟨hs.1, hs.2.trans ht.2⟩
    have hi := h.integrable (hf.smooth s hs').continuous
    refine ⟨hi, integral_mono hi.norm (h.int.norm.const_mul B) fun x => ?_⟩
    rw [norm_mul, Real.norm_eq_abs (f s x)]
    exact mul_le_mul_of_nonneg_right (hb s hs' x) (norm_nonneg _)
  unfold pair primitive
  rw [integral_integral_swap hi]
  simp only [integral_mul_const]

/-- Spatial continuity of the classical time derivative at an interior
time, with no global bound. -/
theorem dt_cont (h : ContinuousOn (Function.uncurry (dt f)) (Ioo 0 S ×ˢ univ))
    (ht : t ∈ Ioo 0 S) : Continuous (dt f t) :=
  h.comp_continuous (f := fun x => (t, x)) (by fun_prop) fun _ => ⟨ht, trivial⟩

/-- Differentiate the test pairing using only a bound on a compact
interior cylinder. -/
theorem deriv (h : Test φ) (hf : SobolevSlab S f)
    (hc : ContinuousOn (Function.uncurry (dt f)) (Ioo 0 S ×ˢ univ))
    (hd : ∀ s ∈ Ioo 0 S, ∀ x, DifferentiableAt ℝ (fun r => f r x) s)
    (ht : t ∈ Ioo 0 S) : HasDerivAt (fun s => pair (f s) φ) (pair (dt f t) φ) t := by
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  have hi : Icc a b ⊆ Ioo 0 S := Icc_subset_Ioo ha hb
  have hc' := hc.mono (prod_mono hi (subset_univ (tsupport φ)))
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.prod h.compact.isCompact).exists_bound_of_continuousOn hc'
  have hs (s : ℝ) (hs : s ∈ Ioo 0 S) :=
    h.integrable (hf.smooth s (Ioo_subset_Icc_self hs)).continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => f s x * φ x) (F' := fun s x => dt f s x * φ x)
    (Icc_mem_nhds hat htb) ?_ (hs t ht) (h.integrable (dt_cont hc ht)).aestronglyMeasurable
    ?_ (h.int.norm.const_mul B) ?_).2
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    exact (hs s hs').aestronglyMeasurable
  · refine ae_of_all _ fun x s hs' => ?_
    by_cases hx : φ x = 0
    · simp [hx]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB (s, x) ⟨hs', subset_closure hx⟩) (norm_nonneg _)
  · exact ae_of_all _ fun x s hs' => (hd s (hi hs') x).hasDerivAt.mul_const (φ x)

end Test

end BoltzmannBlowup.Fluid.Pressure
