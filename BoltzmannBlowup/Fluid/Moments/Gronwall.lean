module

public import BoltzmannBlowup.Fluid.Moments.Displacement

/-!
# Gronwall estimate for the finite differences

For the derivative estimate in `eq:integrated`, the a priori norm
of a difference is finite with a bound independent of its displacement.
One exponential comparison halves this contribution, keeping an error
proportional to the displacement. Iterating and taking a limit gives
the uniform Lipschitz estimate needed before Fatou's lemma.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U B c D L J K t r a : ℝ} {F : Gas}

/-- One-step hypothesis for the derivative argument. -/
def IncrementRate (ε T K : ℝ) (F : Gas) : Prop :=
  ∀ i r, 0 < r → ∀ t ∈ Ico 0 T, ∀ X : ℝ,
    Bound (7/4) (increment i r F t) X →
    Bound (7/4) (increment i r (Mild.signed ε F) t) (K * timeWeight T t * (X+r))

namespace Control

private theorem step (h : Control ε T U B c D F) (hTU : T ≤ U) (hK : 0 ≤ K)
    (hs : IncrementRate ε T K F) (i : Fin 3) (hr : 0 < r)
    (h₀ : Bound (7/4) (increment i r F 0) (r*J))
    (h₁ : ∀ t ∈ Ico 0 T, Bound (7/4) (increment i r F t) (a * Mild.clock T (2*K) t))
    (ha : 0 ≤ a) (ht : t ∈ Ico 0 T) :
    Bound (7/4) (increment i r F t)
      ((r * J + (a+r) / 2) * Mild.clock T (2*K) t) := by
  let W := Mild.clock T (2*K)
  have h₂ (s) (hs' : s ∈ Mild.regularTimes T t) :
      Bound (7/4) (increment i r (Mild.signed ε F) s)
        ((a+r)/2 * (2*K * timeWeight T s * W s)) := by
    have hu : s ∈ Ico 0 T := ⟨hs'.1.1, hs'.1.2.trans_lt ht.2⟩
    refine (hs i r hr s hu _ (h₁ s hu)).widen ?_
    have hw : 1 ≤ W s := Mild.clock_one (by positivity) _ _
    have hp := mul_nonneg hK (Gain.timeWeight_nonneg T s)
    have hl := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr.le hw) hp
    change K * timeWeight T s * (a * W s + r) ≤ _
    linarith only [hl]
  have htu : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans hTU⟩
  have hb := Bound.transport (h.increment_source i r) htu
    ((clock_int ht.1 T (2*K)).const_mul ((a+r)/2)) h₂ ε
  rw [h.increment_eq i r htu]
  refine ((h₀.flight ε (-t)).add hb).widen ?_
  rw [integral_const_mul, Mild.clock_integral h.focus ht.1]
  have hw := Mild.clock_one (show 0 ≤ 2*K by positivity) T t
  have hh := le_mul_of_one_le_right h₀.nonneg hw
  linarith only [hh,ha,hr]

private theorem iterate_bound (h : Control ε T U B c D F) (hTU : T ≤ U) (hK : 0 ≤ K)
    (hs : IncrementRate ε T K F) (i : Fin 3) (hr : 0 < r) (hJ : 0 ≤ J)
    (h₀ : Bound (7/4) (increment i r F 0) (r*J)) (n : ℕ) :
    ∀ t ∈ Ico 0 T, Bound (7/4) (increment i r F t)
      ((r * (2 * (J+1)) + (D+D) * (1/2:ℝ)^n) * Mild.clock T (2*K) t) := by
  have hD := h.nonneg
  induction n with
  | zero =>
    intro t ht
    refine (h.increment_coarse ⟨ht.1,ht.2.le.trans hTU⟩ i r).widen ?_
    rw [pow_zero, mul_one]
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (Mild.clock_one (by positivity) T t))
  | succ n ih =>
    intro t ht
    refine (step h hTU hK hs i hr h₀ ih (by positivity) ht).widen ?_
    apply mul_le_mul_of_nonneg_right _ (Mild.clock_pos _ _ _).le
    rw [pow_succ]
    linarith only [hr]

/-- Uniform control of the spatial difference with the displacement factor. -/
theorem incremental (h : Control ε T U B c D F) (hTU : T ≤ U) (hK : 0 ≤ K)
    (hs : IncrementRate ε T K F) (i : Fin 3) (hr : 0 < r) (hJ : 0 ≤ J)
    (h₀ : Bound (7/4) (increment i r F 0) (r*J)) (ht : t ∈ Ico 0 T) :
    Bound (7/4) (increment i r F t) (r * (2 * (J+1) * Mild.clock T (2*K) U)) := by
  have hbound := iterate_bound h hTU hK hs i hr hJ h₀
  have hcoarse := h.increment_coarse ⟨ht.1,ht.2.le.trans hTU⟩ i r
  refine hcoarse.exact_norm.widen ?_
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have h₂ := (((h₁.const_mul (D+D)).const_add (r*(2*(J+1)))).mul_const
    (Mild.clock T (2*K) t))
  rw [mul_zero, add_zero] at h₂
  refine (le_of_tendsto_of_tendsto tendsto_const_nhds h₂
    (Eventually.of_forall fun n => (hbound n t ht).le)).trans ?_
  rw [← mul_assoc r (2 * (J+1)) (Mild.clock T (2*K) U)]
  exact mul_le_mul_of_nonneg_left
    (Mild.clock_mono (by positivity) _ (ht.2.le.trans hTU)) (by positivity)

/-- The first spatial derivative of the full gas has the required
global moment uniformly up to the focusing time. -/
theorem dx_bound (h : Control ε T U B c D F) (hTU : T ≤ U)
    {A : Gas} (hs : Spatial ε T F A)
    (hL : 0 ≤ L) (hm : IncrementMass T L F) (hJ : 0 ≤ J)
    (h₀ : ∀ i r, 0 < r → Bound (7/4) (increment i r F 0) (r*J)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T, ∀ i, Bound (7/4) (Pulse.dx F i t) C := by
  obtain ⟨K,hK,hk⟩ := h.increment_bound hTU hL hm
  refine ⟨2*(J+1) * Mild.clock T (2*K) U,
    mul_nonneg (by positivity) (Mild.clock_pos _ _ _).le, fun t ht i => ?_⟩
  exact Bound.of_increments (fun x v => (hs.differentiable t ht x v).1)
    (fun r hr => h.incremental hTU hK hk i hr hJ (h₀ i r hr) ht)

end Control

end BoltzmannBlowup.Fluid.Moments
