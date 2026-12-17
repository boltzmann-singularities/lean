module

public import Boltzmann.Angular.Phase
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Time derivatives of the slow term

We pass each derivative through both integrals in `eq:slow` (2.2). The inner
average is dominated on the sphere. For the outer integral we retain the
quadratic cancellation before applying dominated differentiation.
`Angular.hasDerivAt_slow`, `Angular.timeD_slow` and `Angular.slow_bound`
give the derivative identity and the estimate throughout the open slab.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Angular

open MeasureTheory Set Filter Topology

variable {p γ s t ε r : ℝ} {N : Bool} {K i : ℕ} {f g : Gas} {C : ℕ → ℝ}

/-- A derivative in the open slab is an ambient derivative, including for
the top admissible time order. -/
theorem hasDerivAt_timeD (hf : PhaseRegular K f) (hi : i < K) (ht : t ∈ Ioo (0 : ℝ) 2)
    (z : Vel × Vel) :
    HasDerivAt (fun a => slice (timeD i f) a z) (slice (timeD (i + 1) f) t z) t := by
  have h := ((hf.time z.1 z.2).differentiableOn_iteratedDerivWithin
    (Nat.cast_lt.mpr hi) (uniqueDiffOn_Icc (by norm_num))).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hd : DifferentiableAt ℝ (iteratedDeriv i (fun a => f a z.1 z.2)) t := by
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with a ha
    exact (hf.slabD_eq hi.le ha z.1 z.2).symm
  unfold slice timeD
  rw [iteratedDeriv_succ]
  exact hd.hasDerivAt

/-- Differentiation in time under the probability average. -/
theorem hasDerivAt_average (hp : 0 ≤ p) (hf : PhaseRegular K f)
    (ha : Approximation p ε K C f g) (hε : 0 < ε) (hi : i < K)
    (ht : t ∈ Ioo (0 : ℝ) 2) (z : Vel × Vel) (b : ℝ) (e : Vel) :
    HasDerivAt (fun a => average (slice (timeD i f) a) z b e)
      (average (slice (timeD (i + 1) f) t) z b e) t := by
  let M := phaseConstant C * ε * ((2 + ‖z.2‖) ^ K *
    Real.sqrt (1 + |b| ^ 2) ^ (max (((i + 1 : ℕ) : ℝ) - p) 0))
  have h₀ := (smooth_time_slice hf hi.le ht).continuous
  have h₁ := (smooth_time_slice hf hi ht).continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := azimuth e)
    (F := fun a ω => slice (timeD i f) a (z + jump b ω))
    (F' := fun a ω => slice (timeD (i + 1) f) a (z + jump b ω))
    (Ioo_mem_nhds ht.1 ht.2) ?_ (integrable_average h₀ z b e)
    (integrable_average h₁ z b e).aestronglyMeasurable ?_ (integrable_const M) ?_).2
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with a ha'
    exact (integrable_average (smooth_time_slice hf hi.le ha').continuous z b e).aestronglyMeasurable
  · filter_upwards [ae_azimuth e] with ω hω a ha'
    exact (time_localBound hp hf ha hε hi ha' z |b|).value _
      (by rw [add_sub_cancel_left, norm_jump _ hω.1])
  · exact Eventually.of_forall fun _ _ ha' => hasDerivAt_timeD hf hi ha' _

/-- The averaged increment has a genuine time derivative. -/
theorem hasDerivAt_increment (hp : 0 ≤ p) (hf : PhaseRegular K f)
    (ha : Approximation p ε K C f g) (hε : 0 < ε) (hi : i < K)
    (ht : t ∈ Ioo (0 : ℝ) 2) (z : Vel × Vel) (γ r : ℝ) (e : Vel) (ρ : ℝ) :
    HasDerivAt (fun a => increment γ (slice (timeD i f) a) z r e ρ)
      (increment γ (slice (timeD (i + 1) f) t) z r e ρ) t :=
  ((hasDerivAt_average hp hf ha hε hi ht z (r * ρ) e).const_smul (jacobian γ ρ)).sub
    (hasDerivAt_timeD hf hi ht z)

/-- Reflection of the azimuth makes J even in the jump radius. -/
theorem slow_abs (γ : ℝ) (μ : Measure ℝ) (h : Vel → ℝ) (v : Vel) (r : ℝ) (e : Vel) :
    slow γ μ h v |r| e = slow γ μ h v r e := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  rw [abs_of_nonpos hr]
  unfold slow
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  have hneg := (preserve_azimuth_neg e).integral_comp
    (MeasurableEquiv.neg Vel).measurableEmbedding (fun ω => h (v + (r * ρ) • ω))
  simp only [neg_mul, neg_smul]
  rw [show (∫ ω, h (v + -((r * ρ) • ω)) ∂azimuth e) =
      ∫ ω, h (v + (r * ρ) • ω) ∂azimuth e by simpa using hneg]


/-- Joint phase form of J for the solution at a fixed time. -/
theorem slow_slice (γ : ℝ) (μ : Measure ℝ) (f : Gas) (t : ℝ) (x v : Vel) (r : ℝ) (e : Vel) :
    slow γ μ (f t x) v r e = ∫ ρ, increment γ (slice f t) (x, v) r e ρ ∂μ :=
  slow_eq γ μ (slice f t) (x, v) r e

variable (L : AngularLaw s N)

private theorem hasDerivAt_slow_nonneg (hp : Parameters p γ s N) (hf : PhaseRegular K f)
    (ha : Approximation p ε K C f g) (hε : 0 < ε) (hi : i < K)
    (ht : t ∈ Ioo (0 : ℝ) 2) (x v : Vel) (hr : 0 ≤ r) (e : Vel) :
    HasDerivAt (fun a => slow γ L.μ (timeD i f a x) v r e)
      (slow γ L.μ (timeD (i + 1) f t x) v r e) t := by
  have hp' : 0 ≤ p := by linarith [hp.p_gt]
  let M := phaseConstant C * ε * ((2 + ‖v‖) ^ K *
    Real.sqrt (1 + r ^ 2) ^ (max (((i + 1 : ℕ) : ℝ) - p) 0))
  have hb := time_localBound hp' hf ha hε hi.le ht (x, v) r
  have h₁ := smooth_time_slice hf hi ht
  simp only [slow_slice]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a => increment γ (slice (timeD i f) a) (x, v) r e)
    (F' := fun a => increment γ (slice (timeD (i + 1) f) a) (x, v) r e)
    (Ioo_mem_nhds ht.1 ht.2) ?_ (integrable_increment L hb hp.γ_gt hp.γ_le hr e)
    (measurable_increment h₁.continuous _ _ _ _).aestronglyMeasurable ?_
    ((L.integrable_cost r).const_mul (8 * M)) ?_).2
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with a ha'
    exact (measurable_increment (smooth_time_slice hf hi.le ha').continuous _ _ _ _).aestronglyMeasurable
  · filter_upwards [L.ae_mem] with ρ hρ a ha'
    exact norm_increment_le (time_localBound hp' hf ha hε hi ha' (x, v) r)
      hp.γ_gt hp.γ_le hr hρ e
  · exact Eventually.of_forall fun _ _ ha' => hasDerivAt_increment hp' hf ha hε hi ha' _ _ _ _ _

/-- Passage of a time derivative through both angular integrals, retaining the
gain and loss together even for a law of infinite mass. -/
theorem hasDerivAt_slow (hp : Parameters p γ s N) (hf : PhaseRegular K f)
    (ha : Approximation p ε K C f g) (hε : 0 < ε) (hi : i < K)
    (ht : t ∈ Ioo (0 : ℝ) 2) (x v : Vel) (r : ℝ) (e : Vel) :
    HasDerivAt (fun a => slow γ L.μ (timeD i f a x) v r e)
      (slow γ L.μ (timeD (i + 1) f t x) v r e) t := by
  simpa only [slow_abs] using
    hasDerivAt_slow_nonneg L hp hf ha hε hi ht x v (abs_nonneg r) e

/-- Every derivative in `eq:slow` equals the integral computed on the
corresponding time derivative of the solution. -/
theorem timeD_slow (hp : Parameters p γ s N) (hf : PhaseRegular K f)
    (ha : Approximation p ε K C f g) (hε : 0 < ε) (hi : i ≤ K)
    (ht : t ∈ Ioo (0 : ℝ) 2) (x v : Vel) (r : ℝ) (e : Vel) :
    iteratedDeriv i (fun a => slow γ L.μ (f a x) v r e) t =
      slow γ L.μ (timeD i f t x) v r e := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv i (fun a => slow γ L.μ (f a x) v r e) =ᶠ[𝓝 t]
        fun a => slow γ L.μ (timeD i f a x) v r e := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with a ha'
      exact ih (Nat.le_of_lt hi) ha'
    rw [heq.deriv_eq]
    exact (hasDerivAt_slow L hp hf ha hε hi ht x v r e).deriv


/-- Uniform slow-particle estimate for all the differentiated collision
integrals in §2. No restriction on x is needed, and the constant depends
only on the law and the uniform bounds. -/
theorem slow_bound (hp : Parameters p γ s N) (K : ℕ) (C : ℕ → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ} {f g : Gas}, PhaseRegular K f →
      Approximation p ε K C f g → 0 < ε → ∀ {i : ℕ}, i ≤ K →
      ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 2 → ∀ x v : Vel, ‖v‖ ≤ 1 →
      ∀ {r : ℝ}, 0 ≤ r → ∀ e : Vel,
        |slow γ L.μ (timeD i f t x) v r e| ≤
          B * ε * (slowWeight s N r * Real.sqrt (1 + r ^ 2) ^ (max ((i : ℝ) - p) 0)) := by
  obtain ⟨B, hB, h⟩ := L.cost_bound
  have hC := phaseConstant_pos C
  refine ⟨8 * phaseConstant C * 3 ^ K * B, by positivity,
    fun {ε f g} hf ha hε {i} hi {t} ht x v hv {r} hr e => ?_⟩
  have hloc := time_localBound (by linarith [hp.p_gt] : 0 ≤ p) hf ha hε hi ht (x, v) r
  have hv' := pow_le_pow_left₀ (by positivity : 0 ≤ 2 + ‖v‖) (by linarith : 2 + ‖v‖ ≤ 3) K
  have hw := slowWeight_pos s N hr
  rw [← Real.norm_eq_abs, slow_slice]
  refine (norm_integral_increment_le L h hloc hp.γ_gt hp.γ_le hr e).trans ?_
  change 8 * (phaseConstant C * ε * ((2 + ‖v‖) ^ K * _)) * _ ≤ _
  calc
    _ ≤ 8 * (phaseConstant C * ε * (3 ^ K *
        Real.sqrt (1 + r ^ 2) ^ (max ((i : ℝ) - p) 0))) * (B * slowWeight s N r) := by
      gcongr
    _ = _ := by ring

end Boltzmann.Angular
