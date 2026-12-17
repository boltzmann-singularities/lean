module

public import Boltzmann.Construction.Comparison
public import Boltzmann.Geometry.Phi
public import Boltzmann.Data.Transport

/-!
# Transport of the comparison barrier

Section 4, Proposition 3 (`prop:uniform`) and (4.9) `eq:bootstrap`. The primitive
in (3.4) `eq:phi` gives an explicit lower derivative bound for the squared
barrier. This module applies the uniform comparison argument to the actual
weights of the paper and integrates the transport bound in (4.6) `eq:uniform`
across the focus.

Main declarations
* `barrier_sq_transport`
* `barrier_bootstrap`
* `uniform_error_of_transport`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Geometry Set

variable {p η M K ε C D A T t : ℝ}

/-- The comparison barrier W_M with exponential coefficient K = C_*. -/
def barrier (p η M K ε : ℝ) : Gas := fun t x v =>
  M * ε * W p t x v * Real.exp (K * ε * phi η t x v)

/-- The transported envelope is constant along characteristics. -/
theorem W_on_characteristic (p t : ℝ) (y v : Vel) :
    W p t (y + t • v) v = W p 0 y v := by
  have h : Y t (y + t • v) v = Y 0 y v := by
    rw [Y, Y, add_assoc, ← add_smul, add_sub_cancel, sub_zero]
  rw [W, H, h]
  rfl

/-- The comparison barrier is everywhere positive. -/
theorem barrier_pos (hM : 0 < M) (hε : 0 < ε) (p η K t : ℝ) (x v : Vel) :
    0 < barrier p η M K ε t x v :=
  mul_pos (mul_pos (mul_pos hM hε) (W_pos _ _ _ _)) (Real.exp_pos _)

/-- Comparison with the unmodified envelope, uniformly in the strength
of the barrier provided Kε ≤ 1. -/
theorem barrier_bounds (hη : η < 1) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hsmall : K * ε ≤ 1) (ht : t ∈ Icc (0 : ℝ) 2) (p : ℝ) (x v : Vel) :
    M * ε * W p t x v ≤ barrier p η M K ε t x v ∧
      barrier p η M K ε t x v ≤ M * Real.exp 9 * ε * W p t x v := by
  have h := phi_bounds hη ht x v
  have hB := mul_nonneg (mul_nonneg hM hε) (W_pos p t x v).le
  have h₁ : 0 ≤ K * ε * phi η t x v := mul_nonneg (mul_nonneg hK hε) (zero_le_one.trans h.1)
  have h₂ : K * ε * phi η t x v ≤ 9 :=
    (mul_le_of_le_one_left (zero_le_one.trans h.1) hsmall).trans h.2
  exact ⟨le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr h₁),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) hB).trans_eq (by ring)⟩

/-- Continuity of the primitive on the closed slab along a characteristic. -/
theorem phi_continuousOn_characteristic (hη : η < 1) (y v : Vel) :
    ContinuousOn (fun t => phi η t (y + t • v) v) (Icc (0 : ℝ) 2) := by
  simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] using (phi_ac hη y v).continuousOn

/-- Continuity of the barrier along a characteristic, including at time one. -/
theorem barrier_continuousOn_characteristic (hη : η < 1) (y v : Vel) (p M K ε : ℝ) :
    ContinuousOn (fun t => barrier p η M K ε t (y + t • v) v) (Icc (0 : ℝ) 2) := by
  simp only [barrier, W_on_characteristic]
  exact continuousOn_const.mul
    (continuousOn_const.mul (phi_continuousOn_characteristic hη y v)).rexp

/-- Exact transport derivative of the squared barrier off the focus. -/
theorem hasDerivAt_barrier_sq (ht : t ≠ 1) (y v : Vel) (p η M K ε : ℝ) :
    HasDerivAt (fun a => barrier p η M K ε a (y + a • v) v ^ 2)
      (2 * K * ε * deriv (fun a => phi η a (y + a • v) v) t *
        barrier p η M K ε t (y + t • v) v ^ 2) t := by
  have hp := (hasDerivAt_phi ht η y v).differentiableAt.hasDerivAt
  have hb := (((hp.const_mul (K * ε)).exp).const_mul (M * ε * W p 0 y v)).pow 2
  simp only [barrier, W_on_characteristic]
  convert! hb using 1
  norm_num
  ring

/-- The coefficient of the barrier required to absorb the order-independent
constant C in the bootstrap estimate. -/
def comparisonStrength (C η : ℝ) : ℝ := 2 * (C + 1) / (1 - η)

/-- Positivity of the strength for an admissible time weight. -/
theorem comparisonStrength_pos (hC : 0 ≤ C) (hη : η < 1) :
    0 < comparisonStrength C η := by
  unfold comparisonStrength
  exact div_pos (by positivity) (sub_pos.mpr hη)

/-- Transport growth needed for the uniform comparison theorem. -/
theorem barrier_sq_transport (hη₀ : 0 ≤ η) (hη : η < 1) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (ht : t ≠ 1) (p M : ℝ) (y v : Vel) :
    let K := comparisonStrength C η
    2 * (C + 1) * ε * E η t (y + t • v) v * barrier p η M K ε t (y + t • v) v ^ 2 ≤
      deriv (fun a => barrier p η M K ε a (y + a • v) v ^ 2) t := by
  dsimp only
  rw [(hasDerivAt_barrier_sq ht y v p η M (comparisonStrength C η) ε).deriv]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hk := comparisonStrength_pos hC hη
  apply le_trans _ (mul_le_mul_of_nonneg_left (phi_transport hη₀ hη ht y v)
    (by positivity : 0 ≤ 2 * comparisonStrength C η * ε))
  apply le_of_eq
  have := sub_pos.mpr hη
  unfold comparisonStrength
  field_simp

/-- The derivative along free characteristics, evaluated with initial
position y and velocity v. -/
def alongDerivative (g : Gas) (t : ℝ) (y v : Vel) : ℝ :=
  deriv (fun a => g a (y + a • v) v) t

/-- The continuation part of `prop:uniform` in physical variables.
The input `g` is the squared length of the current vector of words.
The estimates `hd` and `hboot` express the fixed-regularisation bound
and `eq:bootstrap`, respectively. No compactness in phase is required. -/
theorem barrier_bootstrap (hη₀ : 0 ≤ η) (hη : η < 1) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hM : 0 < M) (hε : 0 < ε)
    (hsmall : comparisonStrength C η * ε ≤ 1) (hT : T ≤ 2) (g : Gas)
    (hcont : ∀ y v, ContinuousOn (fun t => g t (y + t • v) v) (Icc 0 T))
    (hpos : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, 0 ≤ g t x v)
    (hi : ∀ y v, g 0 y v ≤ (M * ε * W p 0 y v / 2) ^ 2)
    (hd : ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ y v,
      DifferentiableAt ℝ (fun a => g a (y + a • v) v) t ∧
      alongDerivative g t y v ≤
        D * barrier p η M (comparisonStrength C η) ε t (y + t • v) v ^ 2)
    (hboot : ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 →
      (∀ x v, g t x v ≤ barrier p η M (comparisonStrength C η) ε t x v ^ 2) →
      ∀ y v, let B := barrier p η M (comparisonStrength C η) ε t (y + t • v) v
             alongDerivative g t y v ≤ C * ε * E η t (y + t • v) v * B ^ 2 +
               A * (B ^ 2 - g t (y + t • v) v)) :
    ∃ L < (1 : ℝ), ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
      g t x v ≤ L * barrier p η M (comparisonStrength C η) ε t x v ^ 2 := by
  let K := comparisonStrength C η
  let G := fun (z : Vel × Vel) (t : ℝ) => g t (z.1 + t • z.2) z.2
  let W₂ := fun (z : Vel × Vel) (t : ℝ) => barrier p η M K ε t (z.1 + t • z.2) z.2 ^ 2
  let E' := fun (z : Vel × Vel) (t : ℝ) => E η t (z.1 + t • z.2) z.2
  have hW : ∀ z t, 0 < W₂ z t := fun z t => pow_pos (barrier_pos hM hε p η K t _ _) 2
  have hWc : ∀ z, ContinuousOn (W₂ z) (Icc 0 T) := fun z =>
    ((barrier_continuousOn_characteristic hη z.1 z.2 p M K ε).pow 2).mono
      (Icc_subset_Icc le_rfl hT)
  have hGi : ∀ z, G z 0 / W₂ z 0 ≤ 1 / 4 := by
    intro z
    rw [div_le_iff₀ (hW z 0)]
    simp only [G, W₂, zero_smul, add_zero]
    have hB := (barrier_bounds hη hM.le hε.le (comparisonStrength_pos hC hη).le hsmall
      (show (0 : ℝ) ∈ Icc 0 2 by norm_num) p z.1 z.2).1
    have hh := pow_le_pow_left₀ (mul_nonneg (mul_pos hM hε).le (W_pos _ _ _ _).le) hB 2
    unfold K
    linarith only [hi z.1 z.2, hh]
  have hs : ∃ L < (1 : ℝ), ∀ z, ∀ t ∈ Icc (0 : ℝ) T, G z t ≤ L * W₂ z t := by
    refine squared_barrier_comparison G W₂ E' hD hA hC hε
      (fun z => hcont z.1 z.2) hWc (fun _ t ht => hpos t ht _ _) (fun z t _ => hW z t)
      hGi ?_ ?_
    · intro z t ht ht1
      obtain ⟨h₁, h₂⟩ := hd t ht ht1 z.1 z.2
      exact ⟨h₁, (hasDerivAt_barrier_sq ht1 z.1 z.2 p η M K ε).differentiableAt, h₂,
        one_le_E _ _ _ _, barrier_sq_transport hη₀ hη hC hε.le ht1 p M z.1 z.2⟩
    · intro t ht ht1 hall z
      have h' : ∀ x v, g t x v ≤ barrier p η M K ε t x v ^ 2 := by
        intro x v
        simpa only [G, W₂, sub_add_cancel] using hall (x - t • v, v)
      have hh := hboot t ht ht1 h' z.1 z.2
      change deriv (G z) t ≤ C * ε * E' z t * W₂ z t + A * (W₂ z t - G z t) at hh
      apply hh.trans_eq
      have := hW z t
      field_simp
  obtain ⟨L, hL, h⟩ := hs
  refine ⟨L, hL, fun t ht x v => ?_⟩
  simpa only [G, W₂, sub_add_cancel] using h (x - t • v, v) t ht

/-- A bound by the transported weight integrates uniformly even when
the derivative may be singular at one. -/
theorem transport_increment (hη₀ : 0 ≤ η) (hη : η < 1) (hC : 0 ≤ C)
    {y v : Vel} {g : ℝ → ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (hc : ContinuousOn g (Icc 0 t))
    (hd : ∀ a ∈ Ioo 0 t, a ≠ 1 → DifferentiableAt ℝ g a ∧
      |deriv g a| ≤ C * E η a (y + a • v) v) :
    |g t - g 0| ≤ 16 / (1 - η) * C := by
  let Φ := fun a => phi η a (y + a • v) v
  let B := 2 * C / (1 - η)
  have hB : 0 ≤ B := div_nonneg (by positivity) (sub_nonneg.mpr hη.le)
  have hφ := (phi_continuousOn_characteristic hη y v).mono (Icc_subset_Icc le_rfl ht.2)
  have hs : ∀ σ : ℝ, |σ| ≤ 1 → σ * (g t - g 0) ≤ 16 / (1 - η) * C := by
    intro σ hσ
    let F := fun a => σ * g a - B * Φ a
    have hFc : ContinuousOn F (Icc 0 t) :=
      (continuousOn_const.mul hc).sub (continuousOn_const.mul hφ)
    have hF : F t - F 0 ≤ 0 * (t - 0) := by
      apply derivative_upper_across_one ht.1 hFc
      intro a ha ha1
      obtain ⟨h₁, h₂⟩ := hd a ha ha1
      have hΦ := (hasDerivAt_phi ha1 η y v).differentiableAt
      have hF' : HasDerivAt F (σ * deriv g a - B * deriv Φ a) a :=
        (h₁.hasDerivAt.const_mul σ).sub (hΦ.hasDerivAt.const_mul B)
      refine ⟨hF'.differentiableAt, hF'.deriv.trans_le (sub_nonpos.mpr ?_)⟩
      calc
        σ * deriv g a ≤ |σ * deriv g a| := le_abs_self _
        _ ≤ |deriv g a| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hσ
        _ ≤ C * E η a (y + a • v) v := h₂
        _ = B * ((1 - η) / 2 * E η a (y + a • v) v) := by
          unfold B
          have := sub_pos.mpr hη
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (phi_transport hη₀ hη ha1 y v) hB
    have h₀ : 1 ≤ Φ 0 := (phi_bounds hη (by norm_num : (0 : ℝ) ∈ Icc 0 2) _ _).1
    have h₁ : Φ t ≤ 9 := (phi_bounds hη ht _ _).2
    have he : 16 / (1 - η) * C = 8 * B := by unfold B; ring
    unfold F at hF
    rw [he]
    linarith only [hF, mul_le_mul_of_nonneg_left h₀ hB, mul_le_mul_of_nonneg_left h₁ hB]
  exact abs_le.mpr ⟨by linarith [hs (-1) (by norm_num)], by simpa using hs 1 (by norm_num)⟩

/-- The last estimate in `eq:uniform` follows from the middle estimate
and the transported initial values. This applies separately to every word. -/
theorem uniform_error_of_transport (hη₀ : 0 ≤ η) (hη : η < 1) (hC : 0 ≤ C)
    (g : Gas) (ε : ℝ)
    (hc : ∀ y v, ContinuousOn (fun t => g t (y + t • v) v) (Icc 0 2))
    (hd : ∀ a ∈ Ioo (0 : ℝ) 2, a ≠ 1 → ∀ y v,
      DifferentiableAt ℝ (fun r => g r (y + r • v) v) a ∧
      |alongDerivative g a y v| ≤ C * ε ^ 2 * E η a (y + a • v) v * W p a (y + a • v) v)
    (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    |g t x v - g 0 (x - t • v) v| ≤ 16 / (1 - η) * C * ε ^ 2 * W p t x v := by
  let y := x - t • v
  have h₀ := mul_nonneg (mul_nonneg hC (sq_nonneg ε)) (W_pos p 0 y v).le
  have he : y + t • v = x := sub_add_cancel _ _
  have hh := transport_increment hη₀ hη h₀ (y := y) (v := v) ht
    ((hc y v).mono (Icc_subset_Icc le_rfl ht.2)) (by
      intro a ha ha1
      obtain ⟨hg, h⟩ := hd a ⟨ha.1, ha.2.trans_le ht.2⟩ ha1 y v
      refine ⟨hg, h.trans_eq ?_⟩
      rw [W_on_characteristic]
      ring)
  rw [he, zero_smul, add_zero, ← W_on_characteristic p t y v, he] at hh
  exact hh.trans_eq (by ring)

end Boltzmann
