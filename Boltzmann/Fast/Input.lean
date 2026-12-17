module

public import Boltzmann.Fast.Integration
public import Boltzmann.Fast.Measurability
public import Boltzmann.Angular.Time

/-!
# Incoming profiles and estimates for the two factors

For §2, the structure `Bounds` collects precisely the time and phase
bounds used to differentiate and majorise the velocity integral. The
additional sign information is only used for the term with all the
derivatives on the fast particle. `Reference` lets us use one argument
both for `eq:data` (1.2) and for the truncated data of §6.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The two reference profiles for the lower bound at time 1 − u. -/
def Reference (p ε u : ℝ) (g : Gas) : Prop :=
  g = free p ε ∨ g = truncated p ε (1 / u)

/-- A common positive lower coefficient for the two profiles. -/
def refCoeff (p : ℝ) : ℝ := Real.exp (-2) * lowerCoeff p

/-- Strict positivity of the common lower coefficient. -/
theorem refCoeff_pos (p : ℝ) : 0 < refCoeff p :=
  mul_pos (Real.exp_pos _) (lowerCoeff_pos _)

variable {p γ s u t ε D : ℝ} {N : Bool} {i j K : ℕ} {x v z : Vel}
  {μ : Measure ℝ} {f g : Gas} {C : ℕ → ℝ}

/-- Smoothness of the time profile with fixed position and velocity. -/
theorem Reference.contDiff (h : Reference p ε u g) (x z : Vel) (j : ℕ) :
    ContDiff ℝ j (fun t => g t x z) := by
  have hc : ContDiff ℝ j (fun t => free p ε t x z) := by
    unfold free Y
    simp_rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    fun_prop
  rcases h with h | h
  · exact h.symm ▸ hc
  · rw [h]
    exact contDiff_const.mul hc

/-- The tail sign from `eq:fast`, also for the approximation in §6. -/
theorem Reference.pos (h : Reference p ε u g) (hj : j ≤ ⌈p⌉₊)
    (hε : 0 < ε) (hu : 0 < u) (hx : ‖x‖ ≤ 1 / tilt p) (hz : tilt p ^ 2 ≤ ‖z‖) :
    0 < timeD j g (1 - u) x z := by
  rcases h with rfl | rfl
  · exact iteratedDeriv_free_pos hj hε hu.le hx hz
  · exact iteratedDeriv_truncated_pos _ hj hε hu.le hx hz

/-- Both comparison profiles have the quantitative power lower bound on
the same annulus. -/
theorem Reference.lower (h : Reference p ε u g) (hj : j ≤ ⌈p⌉₊)
    (hp : 0 ≤ p) (hε : 0 < ε) (hu : 0 < u) (hx : ‖x‖ ≤ 1 / tilt p)
    (hz : tilt p ^ 2 ≤ ‖z‖) (huz : ‖z‖ ≤ 1 / u) :
    refCoeff p * ε * ‖z‖ ^ ((j : ℝ) - p) ≤ timeD j g (1 - u) x z := by
  have hy : u * ‖z‖ ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hu).mp huz
  rcases h with rfl | rfl
  · refine le_trans ?_ (iteratedDeriv_free_lower hj hp hε.le hu.le hx hz hy)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (lowerCoeff_pos p).le
        (Real.exp_le_one_iff.mpr (by norm_num))) hε.le) (by positivity)
  · exact iteratedDeriv_truncated_lower hj hp hε hu.le hx hz hy huz

/-- On each interior slice the derivative appearing in the approximation
is the ordinary difference of time derivatives. -/
theorem Reference.slabD_sub (h : Reference p ε u g) (hf : PhaseRegular K f)
    (hi : i ≤ K) (ht : t ∈ Ioo (0 : ℝ) 2) (x z : Vel) :
    slabD i (f - g) t x z = timeD i f t x z - timeD i g t x z := by
  have h₁ : ContDiffAt ℝ i (fun a => f a x z) t :=
    ((hf.time x z).contDiffAt (Icc_mem_nhds ht.1 ht.2)).of_le (by exact_mod_cast hi)
  have h₂ := (h.contDiff x z i).contDiffAt (x := t)
  have h₃ : ContDiffAt ℝ i (fun a => (f - g) a x z) t := h₁.sub h₂
  rw [slabD_eq_timeD (Ioo_subset_Icc_self ht) h₃]
  exact iteratedDeriv_sub h₁ h₂

/-- The solution part of the order-zero phase estimate, in a convenient
form for multiplication by an angular factor. -/
theorem solution_bound (hf : PhaseRegular K f) (ha : Approximation p ε K C f g)
    (hε : 0 < ε) (hD : C 0 ≤ D) (hi : i ≤ K) (ht : t ∈ Ioo (0 : ℝ) 2) (x z : Vel) :
    |timeD i f t x z| ≤ D * ε * fastBound p i t x z := by
  have h := (ha.bounds hε hi 0 (Ioo_subset_Icc_self ht) x z).1
  rw [norm_phaseD_zero, hf.slabD_eq hi ht, mul_assoc (C 0 * ε)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hε.le)
    (phase_weight_nonneg p t x z i))

/-- The difference part of `eq:approx`, one power of ε smaller than the solution. -/
theorem Reference.error_bound (h : Reference p ε u g) (hf : PhaseRegular K f)
    (ha : Approximation p ε K C f g) (hε : 0 < ε) (hD : C 0 ≤ D)
    (hi : i ≤ K) (ht : t ∈ Ioo (0 : ℝ) 2) (x z : Vel) :
    |timeD i f t x z - timeD i g t x z| ≤ D * ε ^ 2 * fastBound p i t x z := by
  have he := (ha.bounds hε hi 0 (Ioo_subset_Icc_self ht) x z).2
  rw [norm_phaseD_zero, h.slabD_sub hf hi ht, mul_assoc (C 0 * ε ^ 2)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg ε))
    (phase_weight_nonneg p t x z i))

/-- Inputs to the time differentiation of the velocity integral. The
angular factor is evaluated at fixed r and axis as in `eq:slow`. -/
structure Bounds (p γ s : ℝ) (N : Bool) (μ : Measure ℝ) (D ε : ℝ)
    (f : Gas) (x v : Vel) : Prop where
  /-- Admissible exponents. -/
  params : Parameters p γ s N
  /-- The angular measure may have infinite mass. -/
  sfinite : SFinite μ
  /-- Positive common upper coefficient. -/
  coeff : 0 < D
  /-- Positive amplitude. -/
  amplitude : 0 < ε
  /-- Bound on the position. -/
  position : ‖x‖ ≤ 1
  /-- Bound on the observed velocity. -/
  velocity : ‖v‖ ≤ 1
  /-- Mixed differentiability required for the computation. -/
  regular : PhaseRegular (k p γ s) f
  /-- Order-zero phase bound from `eq:approx`. -/
  fast : ∀ i ≤ k p γ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : Vel,
    |timeD i f t x z| ≤ D * ε * fastBound p i t x z
  /-- Slow-particle bound in `eq:slow`. -/
  angular : ∀ i ≤ k p γ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : Vel,
    |slow γ μ (timeD i f t x) v ‖z - v‖ (z - v)| ≤ D * ε * slowBound p s N i ‖z - v‖
  /-- Differentiation under the angular integral. -/
  angular_deriv : ∀ i < k p γ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : Vel,
    HasDerivAt (fun a => slow γ μ (timeD i f a x) v ‖z - v‖ (z - v))
      (slow γ μ (timeD (i + 1) f t x) v ‖z - v‖ (z - v)) t

/-- The integrand of a single term of the differentiated equation in §2.
The index i counts the derivatives on J, and j those on the incoming particle. -/
def part (γ : ℝ) (μ : Measure ℝ) (f : Gas) (x v : Vel) (i j : ℕ) (t : ℝ) : Vel → ℝ :=
  integrand γ μ (timeD j f t x) (timeD i f t x) v

/-- Interior times before focusing are interior to the closed slab. -/
theorem inside_slab (ht : t ∈ Ioo (0 : ℝ) 1) : t ∈ Ioo (0 : ℝ) 2 :=
  ⟨ht.1, by linarith [ht.2]⟩

/-- Interior times written in the remaining-time variable. -/
theorem inside_before (hu : u ∈ Ioo (0 : ℝ) 1) : 1 - u ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- The bounds needed in the velocity integral follow with one constant
for all profiles satisfying the same approximation estimate. -/
theorem exists_bounds (hp : Parameters p γ s N) (L : AngularLaw s N) (C : ℕ → ℝ) :
    ∃ D : ℝ, 0 < D ∧ C 0 ≤ D ∧ ∀ {ε : ℝ} {f g : Gas}, 0 < ε →
      PhaseRegular (k p γ s) f → Approximation p ε (k p γ s) C f g →
      ∀ {x v : Vel}, ‖x‖ ≤ 1 → ‖v‖ ≤ 1 → Bounds p γ s N L.μ D ε f x v := by
  obtain ⟨A, hA, h⟩ := Angular.slow_bound L hp (k p γ s) C
  have hD := lt_of_lt_of_le hA (le_max_left A (C 0))
  refine ⟨max A (C 0), hD, le_max_right _ _, ?_⟩
  intro ε f g hε hf ha x v hx hv
  refine ⟨hp, angular_sFinite L, hD, hε, hx, hv, hf, ?_, ?_, ?_⟩
  · exact fun _ hi _ ht => solution_bound hf ha hε (le_max_right _ _) hi (inside_slab ht) x
  · intro i hi t ht z
    refine (h hf ha hε hi (inside_slab ht) x v hv (norm_nonneg (z - v)) (z - v)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A (C 0)) hε.le)
      (slowBound_pos p s N i (norm_nonneg (z - v))).le
  · exact fun _ hi _ ht z =>
      Angular.hasDerivAt_slow L hp hf ha hε hi (inside_slab ht) x v ‖z - v‖ (z - v)

namespace Bounds

variable (B : Bounds p γ s N μ D ε f x v)
include B

/-- Joint measurability is used only at fixed time here. -/
theorem measurable_part (hij : i + j ≤ k p γ s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Measurable (part γ μ f x v i j t) := by
  let _ : SFinite μ := B.sfinite
  exact measurable_integrand γ μ
    (measurable_timeD B.regular (by omega) (inside_slab ht) x)
    (measurable_timeD B.regular (by omega) (inside_slab ht) x) v

/-- The direct product estimate, before separating near and far velocities. -/
theorem abs_part (hij : i + j ≤ k p γ s) (ht : t ∈ Ioo (0 : ℝ) 1) (z : Vel) :
    |part γ μ f x v i j t z| ≤ D ^ 2 * ε ^ 2 * joint p γ s N i j t x v z := by
  have hD := B.coeff
  have hε := B.amplitude
  have hγ := Real.rpow_nonneg (norm_nonneg (z - v)) γ
  have hB := slowBound_pos p s N i (norm_nonneg (z - v))
  rw [part, integrand, abs_mul, abs_mul, abs_of_nonneg hγ, mul_right_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (B.angular i (by omega) t ht z) hγ)
    (B.fast j (by omega) t ht z) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold joint
  ring

/-- The product rule in the integrand. The axis is constant as t varies. -/
theorem hasDerivAt_part (hij : i + j < k p γ s) (ht : t ∈ Ioo (0 : ℝ) 1) (z : Vel) :
    HasDerivAt (fun a => part γ μ f x v i j a z)
      (part γ μ f x v i (j + 1) t z + part γ μ f x v (i + 1) j t z) t := by
  have h := Angular.hasDerivAt_timeD B.regular (show j < k p γ s by omega) (inside_slab ht) (x, z)
  exact (h.const_mul (‖z - v‖ ^ γ)).mul (B.angular_deriv i (by omega) t ht z)

end Bounds
end Boltzmann.Fast
