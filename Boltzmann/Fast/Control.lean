module

public import Boltzmann.Fast.WordAlgebra
public import Boltzmann.Data.Moments
public import Boltzmann.Fast.Pair

/-!
# The velocity weight at a fixed time order

In the induction for `eq:approx` (1.3), a transport word on a linear
velocity coefficient costs at most V. The estimates here also extract
the jointly continuous phase derivatives with polynomial velocity decay
needed for the limit operator and its commutation with the fields.

See `Fast.jets_singleton` and `Fast.Control.at_time`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology
open scoped ContDiff

/-- Affine functions of velocity, viewed as gases. -/
def affineV (c : ℝ) (A : Vel →L[ℝ] ℝ) : Gas := fun _ _ v => c + A v

/-- Each generator sends an affine function of velocity to another such function. -/
theorem act_affine (Z : TransportField) (c : ℝ) (A : Vel →L[ℝ] ℝ) :
    ∃ d B, Z.act (affineV c A) = affineV d B := by
  have h (t : ℝ) (x v : Vel) : Z.act (affineV c A) t x v = A (Z.dir t (x,v)).2 := by
    have hd := ((A.comp (ContinuousLinearMap.snd ℝ Vel Vel)).hasFDerivAt
      (x := (x,v))).const_add c
    exact congrArg (fun d : Vel × Vel →L[ℝ] ℝ => d (Z.dir t (x,v))) hd.fderiv
  cases Z with
  | space i =>
    refine ⟨0, 0, ?_⟩
    funext t x v
    simp [h, TransportField.dir, affineV]
  | boost i =>
    refine ⟨A (coord i), 0, ?_⟩
    funext t x v
    simp [h, TransportField.dir, affineV]
  | scale =>
    refine ⟨0, A, ?_⟩
    funext t x v
    simpa [TransportField.dir, affineV] using h t x v
  | rotate i j =>
    refine ⟨0, A.comp (generator i j).toContinuousLinearMap, ?_⟩
    funext t x v
    rw [h, affineV, zero_add]
    rfl

/-- An arbitrary word acting on a component of v has at most linear growth. -/
theorem word_velocity (i : Fin 3) (I : List TransportField) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x v, |word I (velocity i) t x v| ≤ C * bracket v := by
  have he : ∃ c A, word I (velocity i) = affineV c A := by
    induction I with
    | nil =>
      refine ⟨0, EuclideanSpace.proj i, ?_⟩
      funext t x v
      simp [affineV, velocity]
    | cons Z I ih =>
      obtain ⟨c, A, h⟩ := ih
      rw [word_cons, h]
      exact act_affine Z c A
  obtain ⟨c, A, he⟩ := he
  refine ⟨|c| + ‖A‖, by positivity, fun t x v => ?_⟩
  rw [he, affineV, add_mul]
  refine (abs_add_le _ _).trans (add_le_add
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_bracket _)) ?_)
  rw [← Real.norm_eq_abs]
  exact (A.le_opNorm v).trans (mul_le_mul_of_nonneg_left (norm_le_bracket _) (norm_nonneg _))

variable {α : Type*} {ε : α → ℝ} {F : α → Gas} {i : ℕ} {p γ s : ℝ} {N : Bool} {f : Gas} {t : ℝ}

/-- The weight at time order i in the word version of the approximation bound. -/
def timeWeight (p : ℝ) (i : ℕ) (ε : α → ℝ) (a : α) : Gas :=
  fun t x v => ε a * bracket v ^ i * W p t x v

/-- Zeroth order recovers the original profile weight. -/
@[simp] theorem timeWeight_zero (p : ℝ) (ε : α → ℝ) :
    timeWeight p 0 ε = fun a t x v => ε a * W p t x v := by
  funext a t x v
  simp [timeWeight]

/-- Nonnegative amplitudes give a nonnegative envelope. -/
theorem timeWeight_nonneg (hε : ∀ a, 0 ≤ ε a) (p : ℝ) (i : ℕ) (a : α) (t : ℝ) (x v : Vel) :
    0 ≤ timeWeight p i ε a t x v :=
  mul_nonneg (mul_nonneg (hε a) (pow_nonneg (bracket_pos v).le _)) (W_pos _ _ _ _).le

/-- The drift contributes one power to the velocity envelope, uniformly in a. -/
theorem Control.drift (hf : Control (timeWeight p i ε) F) :
    Control (timeWeight p (i + 1) ε) (fun a => Fast.drift (F a)) := by
  have hv (j : Fin 3) : Control (fun (_ : α) _ _ v => bracket v) (fun _ => velocity j) := by
    refine ⟨fun _ _ _ => (component (.inr j)).contDiff, fun I => ?_⟩
    obtain ⟨C, hC, h⟩ := word_velocity j I
    exact ⟨C, hC, fun _ t _ => h t⟩
  let G (j : Fin 3) (a : α) := velocity j * axis (.inl j) (F a)
  have hG (j : Fin 3) : Control (timeWeight p (i+1) ε) (G j) := by
    refine ((hv j).mul (hf.act (.space j))).mono ?_
    intro a t _ x v
    simp only [Pi.mul_apply, timeWeight, pow_succ]
    exact le_of_eq (by ring)
  refine (control_sum (A := Finset.univ) (fun j _ => hG j)).congr ?_
  intro a t _
  rw [Finset.sum_apply, drift_sum]

/-- Before order k all the velocity weights fit under the one integrable envelope. -/
theorem timeWeight_le (hp : Parameters p γ s N) (hi : i < k p γ s)
    (hε : ∀ a, 0 ≤ ε a) (a : α) (t : ℝ) (x v : Vel) :
    timeWeight p i ε a t x v ≤ ε a * bracket v ^ (-residue p γ s) := by
  have hv := bracket_pos v
  have hi' : (i : ℝ) + 1 ≤ k p γ s := by exact_mod_cast hi
  rw [timeWeight, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (W_le_tail (by linarith [hp.p_gt] : 0 ≤ p) t x v) (by positivity)).trans ?_) (hε a)
  rw [← Real.rpow_natCast, ← Real.rpow_add hv]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by unfold residue; linarith)

/-- Full tensor bounds at fixed family index, independent of t and x. -/
theorem Control.tensor (hf : Control (timeWeight p i ε) F)
    (hp : Parameters p γ s N) (hi : i < k p γ s) (hε : ∀ a, 0 ≤ ε a) (a : α) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j (F a) t x v‖ ≤ C * bracket v ^ (-residue p γ s) := by
  obtain ⟨C, hC, h⟩ := phaseD_envelope (timeWeight_nonneg hε p i) hf.smooth hf.words j
  refine ⟨C * ε a, mul_nonneg hC (hε a), fun t ht x v => ?_⟩
  rw [mul_assoc]
  exact (h a t ht x v).trans (mul_le_mul_of_nonneg_left (timeWeight_le hp hi hε a t x v) hC)

/-- The velocity jet needed to differentiate through the similarity flow. -/
theorem Control.velocityJet (hf : Control (timeWeight p i ε) F)
    (hp : Parameters p γ s N) (hi : i < k p γ s) (hε : ∀ a, 0 ≤ ε a) (a : α) :
    ∃ C, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x, VelocityJet (residue p γ s) C (F a t x) := by
  obtain ⟨M, hM, h₀⟩ := hf.tensor hp hi hε a 0
  obtain ⟨D, hD, h₂⟩ := hf.tensor hp hi hε a 2
  refine ⟨M + D, fun t ht x => velocityJet_of_phase (add_nonneg hM hD)
    (hf.smooth a t ht) (fun v => ?_) (fun v => ?_)⟩
  · rw [Real.norm_eq_abs, ← norm_phaseD_zero]
    exact (h₀ t ht x v).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD) (Real.rpow_nonneg (bracket_pos _).le _))
  · exact (h₂ t ht x v).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hM) (Real.rpow_nonneg (bracket_pos _).le _))

/-- Recover the joint decay class whenever phase continuity is known. -/
theorem Control.jetDecay (hf : Control (timeWeight p i ε) F)
    (hp : Parameters p γ s N) (hi : i < k p γ s) (hε : ∀ a, 0 ≤ ε a)
    {a : α} {S : Set ℝ} (hS : S ⊆ Icc 0 2) (hj : Jets S (F a)) :
    JetDecay S (residue p γ s) (F a) := by
  refine jetDecay_of_tensor hj ?_
  intro j t _ x
  obtain ⟨C, hC, h⟩ := hf.tensor hp hi hε a j
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h y.1 (hS hy.1) y.2

/-- A single smooth time slice has continuous jets over that one-point time domain. -/
theorem jets_singleton (h : ContDiff ℝ ∞ (atTime f t)) : Jets {t} f := by
  refine jets_of_tensor (fun u hu => ?_) (fun j => ?_)
  · obtain rfl : u = t := hu
    exact h
  · have hc : Continuous (fun y : ℝ × Vel × Vel =>
        iteratedFDeriv ℝ j (atTime f t) y.2) :=
      (h.continuous_iteratedFDeriv (m := j) (by simp)).comp continuous_snd
    refine hc.continuousOn.congr ?_
    intro y hy
    have he : y.1 = t := hy.1
    subst t
    rfl

/-- The spatial differentiation results apply to any word at a fixed time. -/
theorem Control.at_time (hf : Control (timeWeight p i ε) F)
    (hp : Parameters p γ s N) (hi : i < k p γ s) (hε : ∀ a, 0 ≤ ε a)
    (a : α) (ht : t ∈ Icc (0 : ℝ) 2) :
    JetDecay {t} (residue p γ s) (F a) :=
  hf.jetDecay hp hi hε (singleton_subset_iff.mpr ht) (jets_singleton (hf.smooth a t ht))

end Boltzmann.Fast
