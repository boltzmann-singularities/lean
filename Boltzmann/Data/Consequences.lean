module

public import Boltzmann.Data.Povzner.Construction
public import Boltzmann.Data.Povzner.Conservation
public import Boltzmann.Data.Schwartz
public import Boltzmann.Data.Sobolev
public import Boltzmann.Data.Entropy

/-!
# Consequences of the diagonal compactness theorem

This file applies the estimates of §§1 and 5 to a whole family of solutions
constructed with uniform bounds. The external parameter can include ε and a
velocity cutoff. For Theorem 1 (`theo:main` (i)–(ii)) it gives conservation,
entropy, phase moments, uniform Sobolev bounds and continuity. The rapid decay
statements supply the hypotheses for joint smoothness off the focus and on the
full slab for the Schwartz data.

The main results in `UniformPhaseLimit` are `sobolev`, `integral_bounds`,
`density_bounds`, `conservation`, `rapid_H` and `rapid_truncated`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.UniformPhaseLimit
open MeasureTheory Set Geometry
open scoped ContDiff

variable {α : Type*} {ε : α → ℝ} {F : α → ℕ → Gas} {G f : α → Gas} {φ : α → ℕ → ℕ}
  {p γ s η : ℝ} {N : Bool} {D : Gas} (h : UniformPhaseLimit p ε F G φ f)

include h

/-- The limiting gas is smooth in phase variables at every time. -/
theorem phase_smooth (a : α) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => f a t z.1 z.2) := by
  simpa only [slabD_zero] using (h.regular a).phase 0 le_rfl t ht

/-- Joint continuity of the limiting gas. -/
theorem gas_continuous (a : α) :
    ContinuousOn (fun z : ℝ × Vel × Vel => f a z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ) := by
  have hc := (h.regular a).joint 0 le_rfl 0
  rw [slabD_zero] at hc
  exact (continuousMultilinearCurryFin0 ℝ (Vel × Vel) ℝ).continuous.comp_continuousOn hc

/-- Uniform, amplitude-linear tensor estimates on the slab. -/
theorem tensor_bounds (he : ∀ a, 0 < ε a) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ a j, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j (f a) t x v‖ ≤ C j * ε a * W p t x v := by
  obtain ⟨C, hC, hb⟩ := h.approximation
  refine ⟨C, hC, fun a j t ht x v => ?_⟩
  simpa only [slabD_zero, pow_zero, mul_one] using
    ((hb a).bounds (he a) le_rfl j ht x v).1

/-- Inhomogeneous Sobolev continuity and a common bound on the Sobolev
norm, linear in ε and independent of the external parameter. -/
theorem sobolev (hp : 5 < p) (he : ∀ a, 0 < ε a) (r : ℝ) (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 < B ∧ ∀ a, ContinuousSobolev r (f a) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, phaseNorm r (fun z => f a t z.1 z.2) ≤ B * ε a := by
  obtain ⟨C, hC, hb⟩ := h.tensor_bounds he
  let n := ⌈2 * r + 4⌉₊
  let M := frequencyBound p n C * Real.sqrt (∫ w, frequencyTail w)
  refine ⟨|M| + 1, by positivity, fun a => ⟨?_, ?_⟩⟩
  · exact continuousSobolev_of_W hp (h.phase_smooth a) (h.gas_continuous a)
      (fun j => ⟨C j * ε a, mul_nonneg (hC j) (he a).le, hb a j⟩) r hr
  intro t ht
  apply (phaseNorm_le_of_W hp hr (he a).le (Nat.le_ceil (2 * r + 4))
    (h.phase_smooth a) hC (hb a) t ht).2.trans
  exact mul_le_mul_of_nonneg_right ((le_abs_self M).trans
    (le_add_of_nonneg_right zero_le_one)) (he a).le

/-- Uniform integrability of the spatial second moment and absolute entropy.
Both bounds are independent of time and any additional velocity cutoff. -/
theorem integral_bounds (hp : 5 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, 0 ≤ ε a → ∀ t ∈ Icc (0 : ℝ) 2,
      IntegralBound (fun z : Vel × Vel => ‖z.1‖ ^ 2 * f a t z.1 z.2)
        (C * ε a * 16 * weightMass (p - 2)) volume ∧
      IntegralBound (fun z : Vel × Vel => f a t z.1 z.2 * |Real.log (f a t z.1 z.2)|)
        (entropyBound p (C * ε a)) volume := by
  obtain ⟨C, hC, hb⟩ := h.words []
  refine ⟨C, hC, fun a he t ht => ?_⟩
  have hm := (h.phase_smooth a t ht).continuous.measurable
  have hn (z : Vel × Vel) := h.nonneg a t ht z.1 z.2
  have hw (x v : Vel) : f a t x v ≤ C * ε a * W p t x v := by
    apply (le_abs_self _).trans
    rw [mul_assoc]
    exact hb a t ht x v
  have h₁ := spatial_moment_of_W hp (mul_nonneg hC he) ht hm hn hw
  have h₂ := absolute_entropy_of_W hp (mul_nonneg hC he) ht hm hn hw
  exact ⟨⟨h₁.1, h₁.2⟩, ⟨h₂.1, h₂.2⟩⟩

/-- Local mass and energy densities are bounded independently of x and t. -/
theorem density_bounds (hp : 5 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, 0 ≤ ε a → ∀ t ∈ Icc (0 : ℝ) 2, ∀ x : Vel,
      IntegralBound (f a t x) (C * ε a * tailMass p) volume ∧
      IntegralBound (fun v => ‖v‖ ^ 2 * f a t x v)
        (C * ε a * ∫ v : Vel, ‖v‖ ^ 2 * bracket v ^ (-p)) volume := by
  obtain ⟨C, hC, hb⟩ := h.words []
  refine ⟨C, hC, fun a he t ht x => ?_⟩
  have hm : Measurable (f a t x) :=
    (h.phase_smooth a t ht).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hw (v : Vel) : f a t x v ≤ C * ε a * W p t x v := by
    apply (le_abs_self _).trans
    rw [mul_assoc]
    exact hb a t ht x v
  obtain ⟨hi, hi', ha, hb'⟩ :=
    mass_energy_density_of_W hp (mul_nonneg hC he) t x hm (h.nonneg a t ht x) hw
  exact ⟨⟨hi, ha⟩, ⟨hi', hb'⟩⟩

variable (hp : Parameters p γ s N) (L : AngularLaw s N)
  (he : ∀ a, 0 < ε a) (he' : ∀ a, ε a ≤ 1)
  {J : ℕ → ℕ} (hJ : ∀ i, 0 < J i)
  (hu : UniformWords p η (fun a : α × ℕ => ε a.1) (fun a => F a.1 a.2) D)
  (hr : ∀ a i, Regularized p (radialApprox γ (J i)) (L.μn (J i)) (G a 0) 2 (F a i))

include hp L he he' hJ hu hr

/-- Conservation of mass, all components of momentum and kinetic energy
at every time of the limiting solution. -/
theorem conservation (a : α) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    moment (fun _ => 1) (f a) t = moment (fun _ => 1) (f a) 0 ∧
    (∀ i : Fin 3, moment (fun v => v i) (f a) t = moment (fun v => v i) (f a) 0) ∧
    moment (fun v => ‖v‖ ^ 2) (f a) t = moment (fun v => ‖v‖ ^ 2) (f a) 0 := by
  obtain ⟨_, _, hf⟩ := h.moment_families hp L hu he he' hJ hr
  exact (hf a).conservation ht

/-- Rapid decay in H uniformly through the focusing time. -/
theorem rapid_H (a : α) (hG : ∀ x v, G a 0 x v ≤ datum p (ε a) x v) :
    Rapid (f a) H := by
  obtain ⟨_, _, hf⟩ := h.moment_families hp L hu he he' hJ hr
  obtain ⟨C, _, hb⟩ := h.approximation
  apply Povzner.rapid_of_approximation .spatial (by linarith [hp.p_gt]) (he a)
    (h.nonneg a) (h.phase_smooth a) (hb a)
  apply (hf a).spatial_all
  exact fun i x v => ((hr a (φ a i)).initial x v).trans_le (hG x v)

/-- With velocity cutoff the full phase decay gives a Schwartz map
at each time, and the velocity decay can be used in the evolution law. -/
theorem rapid_truncated (a : α) {R : ℝ} (hR : 0 < R)
    (hG : ∀ x v, G a 0 x v ≤ truncated p (ε a) R 0 x v) :
    Rapid (f a) (fun _ _ v => bracket v) ∧
    Rapid (f a) (fun _ x v => phaseRadius (x, v)) ∧
    ∀ t ∈ Icc (0 : ℝ) 2, ∃ g : SchwartzMap (Vel × Vel) ℝ, ∀ x v, g (x, v) = f a t x v := by
  obtain ⟨_, _, hf⟩ := h.moment_families hp L hu he he' hJ hr
  obtain ⟨C, _, hb⟩ := h.approximation
  have hV : Rapid (f a) (fun _ _ v => bracket v) := by
    rw [← Povzner.Mode.weight_velocity]
    apply Povzner.rapid_of_approximation .velocity (by linarith [hp.p_gt]) (he a)
      (h.nonneg a) (h.phase_smooth a) (hb a)
    rw [Povzner.Mode.weight_velocity]
    apply (hf a).velocity_all hR
    exact fun i x v => ((hr a (φ a i)).initial x v).trans_le (hG x v)
  have hH := h.rapid_H hp L he he' hJ hu hr a (fun x v => (hG x v).trans
    (mul_le_of_le_one_left (free_pos p (he a) 0 x v).le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (bracket v))) (sq_nonneg R)))))
  have ht := hH.phase hV
  exact ⟨hV, ht, fun t htime => ⟨ht.schwartz htime (h.phase_smooth a t htime),
    ht.schwartz_apply htime (h.phase_smooth a t htime)⟩⟩

end Boltzmann.UniformPhaseLimit
