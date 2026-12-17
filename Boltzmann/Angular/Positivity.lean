module

public import Boltzmann.Angular.Gain

/-!
# Strict positivity away from the focusing time

Section 5, Regularity and positivity, and `theo:main` (i). The approximation
at order zero produces a positive value at the unique velocity with
transported position zero. A continuity argument and iteration of the
gain estimate spread this value to the whole velocity space.

Theorem 1 (`theo:main`). See `Approximation.exists_positive_velocity` and
`Solves.positive_off_focus`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set Topology Metric

variable {p γ s ε : ℝ} {N : Bool} {L : AngularLaw s N} {f : Gas} {T t : ℝ} {x b : Vel}

/-- At a fixed position and a positive time, strict positivity at a
single velocity spreads to all velocities for any classical solution. -/
theorem positive_of_positive_velocity (ht : t ∈ Ioc (0 : ℝ) T)
    (hclass : ∀ v, ClassicalAt γ L.μ f T t x v)
    (hn : ∀ r ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ f r y w)
    (hc : Continuous (f t x)) (hb : 0 < f t x b) :
    ∀ v, 0 < f t x v := by
  have : SFinite L.μ := by unfold AngularLaw.μ AngularLaw.thetaMeasure; infer_instance
  obtain ⟨a, ha, hμ⟩ := L.positive_interval
  have hseed : ∀ᶠ z in 𝓝 b, 0 < f t x z :=
    continuousAt_const.eventually_lt hc.continuousAt hb
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hseed
  have hA := stretch_pos a
  have hexpand : ∀ n : ℕ, ∀ v, ‖v - b‖ < stretch a ^ n * R → 0 < f t x v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [pow_zero, one_mul] at hv
      exact hball (mem_ball.mpr (by rwa [dist_eq_norm]))
    | succ n ih =>
      intro v hv
      rw [pow_succ', mul_assoc] at hv
      have hn' := hn t (Ioc_subset_Icc_self ht) x
      by_contra! h
      have hz := le_antisymm h (hn' v)
      exact ((hclass v).collision.positive_at_zero hc.measurable hn' hz
        (mul_pos (pow_pos hA n) hR) ih ha.1 hμ hv).not_ge
          ((hclass v).nonpos_at_zero ht hn hz)
  intro v
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (‖v - b‖ / R) (one_lt_stretch ha.1)
  exact hexpand n v ((div_lt_iff₀ hR).mp h)

/-- At the velocity with Y = 0, the small uniform error is strictly
smaller than the positive free profile. -/
theorem Approximation.exists_positive_velocity {K : ℕ} {C : ℕ → ℝ}
    (ha : Approximation p ε K C f (free p ε)) (hε : 0 < ε) (hsmall : C 0 * ε < 1)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1) (x : Vel) :
    ∃ v, 0 < f t x v := by
  let v := (1 - t)⁻¹ • (-x)
  have hy : Y t x v = 0 := by
    rw [Y, smul_inv_smul₀ (sub_ne_zero.mpr ht'.symm), add_neg_cancel]
  have hW : W p t x v = bracket v ^ (-p) := by simp [W, H, hy, show bracket 0 = 1 by simp [bracket]]
  have hf : free p ε t x v = ε * bracket v ^ (-p) := by simp [free, hy]
  have hb := (ha.bounds hε (Nat.zero_le _) 0 ht x v).2
  simp only [slabD_zero, norm_phaseD_zero, Pi.sub_apply, pow_zero, mul_one, hW, hf] at hb
  have hlt : C 0 * ε ^ 2 * bracket v ^ (-p) < ε * bracket v ^ (-p) := by
    apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos (bracket_pos _) _)
    nlinarith only [mul_lt_mul_of_pos_right hsmall hε]
  exact ⟨v, by linarith only [(abs_lt.mp (hb.trans_lt hlt)).1]⟩

/-- Strict positivity in `theo:main` (i), up to and including the outer
time endpoints. Only the order-zero approximation bound is used. -/
theorem Solves.positive_off_focus {K : ℕ} {C : ℕ → ℝ}
    (hs : Solves γ L.μ (datum p ε) f) (ha : Approximation p ε K C f (free p ε))
    (hε : 0 < ε) (hsmall : C 0 * ε < 1) (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1)
    (x v : Vel) : 0 < f t x v := by
  rcases ht.1.eq_or_lt with he | he
  · subst t
    rw [hs.initial, datum, free]
    exact mul_pos (mul_pos hε (Real.rpow_pos_of_pos (bracket_pos _) _)) (Real.exp_pos _)
  obtain ⟨b, hb⟩ := ha.exists_positive_velocity hε hsmall ht ht' x
  exact positive_of_positive_velocity ⟨he, ht.2⟩ (hs.classical t ht ht' x) hs.nonneg
    (hs.continuous.comp_continuous (f := fun w : Vel => (t, x, w)) (by fun_prop)
      (fun _ => ⟨ht, mem_univ _⟩)) hb v

end Boltzmann
