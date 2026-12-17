module

public import Landau.Data.Analytic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.FieldSimp

/-!
# Differentiating the profile at the local spatial scale

Section 2, (2.2) (`eq:weight`). We prove the estimate for all mixed
directions, including derivatives of every order of pⱼ. At a point (y,v)
we freeze a spatial length a with 0 ≤ a ≤ 1 and aζ ≤ 1 and differentiate
in directions (a h₁,h₂). The normalised projections of v, y and D(R)y,
the reciprocals of their brackets, aζ and sζ/λ generate an algebra of
bounded coefficients. Each directional derivative maps this algebra
into itself. The derivative of pⱼ divided by pⱼ is in the algebra.

`weight_fixed_derivatives` records the resulting estimate at any fixed
list of directions. The use of a differential algebra follows the
method of `BoltzmannBlowup.Data.Chain` (focusing, 7d12bcb), with separate
spatial scales and generators for both localisations in the Landau data.
-/

@[expose] public section
noncomputable section

open scoped ContDiff
open Set

namespace Landau
namespace WeightAlgebra

private abbrev Param := ℝ × Ici (0 : ℝ)
private abbrev Coeff := Param → Phase → ℝ

/- The parameters a and s are held fixed while differentiating. -/
private def step (p : Param) (h : Phase) : Phase := (p.1 • h.1, h.2)

private def R (z : Phase) := bracket z.2
private def W (z : Phase) := bracket z.1
private def E (z : Phase) := Real.exp 1 + R z
private def J (z : Phase) := L (R z)
private def d (z : Phase) := D (R z)
private def b (z : Phase) := B (R z)
private def T (z : Phase) := bracket (d z • z.1)
private def H (u : Vel) (z : Phase) := inner ℝ z.2 u * (R z)⁻¹
private def Y (u : Vel) (z : Phase) := inner ℝ z.1 u * (W z)⁻¹
private def X (u : Vel) (z : Phase) := d z * inner ℝ z.1 u * (T z)⁻¹
private def δ (p : Param) (z : Phase) := p.1 * d z * (T z)⁻¹
private def ρ (p : Param) (z : Phase) :=
  (p.2 : ℝ) * zeta z.1 z.2 * (lam p.2 z.1 z.2)⁻¹

private theorem pos_R (z : Phase) : 0 < R z := bracket_pos _
private theorem pos_W (z : Phase) : 0 < W z := bracket_pos _
private theorem pos_E (z : Phase) : 0 < E z := add_pos (Real.exp_pos _) (pos_R z)
private theorem pos_J (z : Phase) : 0 < J z := L_pos (pos_R z).le
private theorem pos_d (z : Phase) : 0 < d z := D_pos (pos_R z)
private theorem pos_T (z : Phase) : 0 < T z := bracket_pos _
private theorem pos_lam (p : Param) (z : Phase) : 0 < lam p.2 z.1 z.2 :=
  zero_lt_one.trans_le (one_le_lam p.2.property _ _)

/- First derivatives along a frozen phase direction. -/
private def Slope (h : Phase) (f g : Coeff) : Prop :=
  ∀ (p : Param) (z : Phase),
    HasDerivAt (fun t : ℝ => f p (z + t • step p h)) (g p z) 0

variable {h : Phase} {f g f' g' : ℝ × Set.Ici (0 : ℝ) → Phase → ℝ}

private theorem Slope.add (df : Slope h f f') (dg : Slope h g g') :
    Slope h (fun p z => f p z + g p z) (fun p z => f' p z + g' p z) :=
  fun p z => (df p z).add (dg p z)

private theorem Slope.neg (df : Slope h f f') :
    Slope h (fun p z => -f p z) (fun p z => -f' p z) :=
  fun p z => (df p z).neg

private theorem Slope.mul (df : Slope h f f') (dg : Slope h g g') :
    Slope h (fun p z => f p z * g p z)
      (fun p z => f' p z * g p z + f p z * g' p z) := by
  intro p z
  have hp := (df p z).mul (dg p z)
  simp only [zero_smul, add_zero] at hp
  exact hp

private theorem Slope.inv (df : Slope h f f') (hf : ∀ p z, 0 < f p z) :
    Slope h (fun p z => (f p z)⁻¹)
      (fun p z => -f' p z * (f p z)⁻¹ ^ 2) := by
  intro p z
  have hp := (df p z).inv (hf _ _).ne'
  simp only [zero_smul, add_zero, div_eq_mul_inv, inv_pow] at hp ⊢
  exact hp

private theorem Slope.log (df : Slope h f f') (hf : ∀ p z, 0 < f p z) :
    Slope h (fun p z => Real.log (f p z))
      (fun p z => f' p z * (f p z)⁻¹) := by
  intro p z
  simpa only [zero_smul, add_zero, div_eq_mul_inv] using (df p z).log (hf _ _).ne'

private theorem Slope.rpow (df : Slope h f f') (hf : ∀ p z, 0 < f p z) (a : ℝ) :
    Slope h (fun p z => f p z ^ a)
      (fun p z => f p z ^ a * (f' p z * a * (f p z)⁻¹)) := by
  intro p z
  have hp := (df p z).rpow_const (p := a) (.inl (hf _ _).ne')
  simp only [zero_smul, add_zero] at hp
  rw [show f' p z * a * f p z ^ (a - 1) =
      f p z ^ a * (f' p z * a * (f p z)⁻¹) by
    rw [Real.rpow_sub_one (hf p z).ne', div_eq_mul_inv]
    ring] at hp
  exact hp

private theorem Slope.change (df : Slope h f f') (a : ∀ p z, f' p z = g' p z) :
    Slope h f g' := fun p z => (a p z) ▸ df p z

private theorem slope_lin (x u : Vel) :
    HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x

private theorem slope_bracket (x u : Vel) :
    HasDerivAt (fun t : ℝ => bracket (x + t • u))
      (inner ℝ x u * (bracket x)⁻¹) 0 := by
  have ha := ((slope_lin x u).norm_sq.const_add (1 : ℝ)).sqrt (by positivity)
  simp only [zero_smul, add_zero] at ha
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv] at ha
  exact ha

private theorem slope_R (h : Phase) : Slope h (fun _ => R) (fun _ => H h.2) :=
  fun _ z => slope_bracket z.2 h.2

private theorem slope_W (h : Phase) :
    Slope h (fun _ => W) (fun p z => p.1 * Y h.1 z) := by
  intro p z
  have he := slope_bracket z.1 (p.1 • h.1)
  rw [real_inner_smul_right, mul_assoc] at he
  exact he

private theorem slope_E (h : Phase) : Slope h (fun _ => E) (fun _ => H h.2) :=
  fun p z => (slope_R h p z).const_add (Real.exp 1)

private theorem slope_J (h : Phase) :
    Slope h (fun _ => J) (fun _ z => H h.2 z * (E z)⁻¹) :=
  (slope_E h).log (fun _ => pos_E)

private def rate (h : Phase) (a c : ℝ) (z : Phase) :=
  H h.2 z * a * (R z)⁻¹ + H h.2 z * (E z)⁻¹ * c * (J z)⁻¹

private theorem slope_powers (h : Phase) (a c : ℝ) :
    Slope h (fun _ z => R z ^ a * J z ^ c)
      (fun _ z => R z ^ a * J z ^ c * rate h a c z) := by
  apply (((slope_R h).rpow (fun _ => pos_R) a).mul
    ((slope_J h).rpow (fun _ => pos_J) c)).change
  intro p z
  unfold rate
  ring

private theorem slope_d (h : Phase) :
    Slope h (fun _ => d) (fun _ z => d z * rate h 1 (1 / 4) z) := by
  have he : d = fun z => R z ^ (1 : ℝ) * J z ^ (1 / 4 : ℝ) := by
    funext z
    rw [Real.rpow_one]
    rfl
  rw [he]
  exact slope_powers h _ _

private theorem slope_b (h : Phase) :
    Slope h (fun _ => b) (fun _ z => b z * rate h (-2) (-(3 / 4)) z) := by
  have he : b = fun z => R z ^ (-(2 : ℝ)) * J z ^ (-(3 / 4) : ℝ) := by
    funext z
    rw [Real.rpow_neg (pos_R z).le, Real.rpow_neg (pos_J z).le,
      Real.rpow_two, ← mul_inv, ← one_div]
    rfl
  rw [he]
  exact slope_powers h _ _

private theorem slope_inner_v (h : Phase) (u : Vel) :
    Slope h (fun _ z => inner ℝ z.2 u) (fun _ _ => inner ℝ h.2 u) := by
  intro p z
  change HasDerivAt (fun t : ℝ => inner ℝ (z.2 + t • h.2) u) (inner ℝ h.2 u) 0
  simpa only [inner_zero_right, zero_add] using
    (slope_lin z.2 h.2).inner ℝ (hasDerivAt_const (0 : ℝ) u)

private theorem slope_inner_y (h : Phase) (u : Vel) :
    Slope h (fun _ z => inner ℝ z.1 u) (fun p _ => p.1 * inner ℝ h.1 u) := by
  intro p z
  change HasDerivAt (fun t : ℝ => inner ℝ (z.1 + t • p.1 • h.1) u) (p.1 * inner ℝ h.1 u) 0
  simpa only [inner_zero_right, zero_add, real_inner_smul_left] using
    (slope_lin z.1 (p.1 • h.1)).inner ℝ (hasDerivAt_const (0 : ℝ) u)

private def tau (h : Phase) (p : Param) (z : Phase) :=
  (1 - (T z)⁻¹ ^ 2) * rate h 1 (1 / 4) z + δ p z * X h.1 z

private theorem slope_T (h : Phase) :
    Slope h (fun _ => T) (fun p z => T z * tau h p z) := by
  intro p z
  have h₁ := (slope_d h p z).smul (slope_lin z.1 (p.1 • h.1))
  have h₂ := (h₁.norm_sq.const_add (1 : ℝ)).sqrt (by positivity)
  simp only [Pi.smul_apply', zero_smul, add_zero] at h₂
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at h₂
  rw [add_comm (d z • p.1 • h.1)] at h₂
  change HasDerivAt (fun t : ℝ => T (z + t • step p h)) (inner ℝ (d z • z.1)
    ((d z * rate h 1 (1/4) z) • z.1 + d z • (p.1 • h.1)) / T z) 0 at h₂
  have ht := pos_T z
  have ht₂ : T z ^ 2 = 1 + d z ^ 2 * ‖z.1‖ ^ 2 := by
    rw [T, bracket_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show inner ℝ (d z • z.1)
      ((d z * rate h 1 (1/4) z) • z.1 + d z • (p.1 • h.1)) / T z =
      T z * tau h p z by
    rw [inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      real_inner_smul_right]
    unfold tau δ X
    field_simp
    rw [ht₂]
    ring] at h₂
  exact h₂

private def kappa (h : Phase) (p : Param) (z : Phase) :=
  rate h 1 (1 / 4) z - tau h p z

private theorem slope_zeta (h : Phase) :
    Slope h (fun _ z => zeta z.1 z.2) (fun p z => zeta z.1 z.2 * kappa h p z) := by
  have he (z : Phase) : zeta z.1 z.2 = d z * (T z)⁻¹ := div_eq_mul_inv _ _
  simp only [he]
  apply ((slope_d h).mul ((slope_T h).inv (fun _ => pos_T))).change
  intro p z
  unfold kappa
  have ht := pos_T z
  field_simp
  ring

private theorem slope_delta (h : Phase) :
    Slope h δ (fun p z => δ p z * kappa h p z) := by
  intro p z
  have hz := (slope_zeta h p z).const_mul p.1
  have he (w : Phase) : p.1 * zeta w.1 w.2 = δ p w := by
    rw [zeta, div_eq_mul_inv, ← mul_assoc]
    rfl
  rw [← mul_assoc, he] at hz
  simp_rw [he] at hz
  exact hz

private theorem slope_lam (h : Phase) :
    Slope h (fun p z => lam p.2 z.1 z.2)
      (fun p z => lam p.2 z.1 z.2 * (ρ p z * kappa h p z)) := by
  intro p z
  have hz := ((slope_zeta h p z).const_mul (p.2 : ℝ)).const_add (1 : ℝ)
  have hl := pos_lam p z
  rw [show (p.2 : ℝ) * (zeta z.1 z.2 * kappa h p z) =
      lam p.2 z.1 z.2 * (ρ p z * kappa h p z) by unfold ρ; field_simp] at hz
  exact hz

private theorem slope_rho (h : Phase) :
    Slope h ρ (fun p z => ρ p z * ((1 - ρ p z) * kappa h p z)) := by
  have hsz : Slope h (fun p z => (p.2 : ℝ) * zeta z.1 z.2)
      (fun p z => (p.2 : ℝ) * (zeta z.1 z.2 * kappa h p z)) :=
    fun p z => (slope_zeta h p z).const_mul _
  apply (hsz.mul ((slope_lam h).inv pos_lam)).change
  intro p z
  have hl := pos_lam p z
  unfold ρ
  field_simp
  ring

private theorem slope_X (h : Phase) (u : Vel) :
    Slope h (fun _ => X u)
      (fun p z => X u z * kappa h p z + δ p z * inner ℝ h.1 u) := by
  apply (((slope_d h).mul (slope_inner_y h u)).mul
    ((slope_T h).inv (fun _ => pos_T))).change
  intro p z
  have ht := pos_T z
  unfold X kappa δ
  field_simp
  ring

private theorem slope_phi (h : Phase) :
    Slope h (fun _ z => Phi (d z • z.1))
      (fun p z => Phi (d z • z.1) * (-10 * tau h p z)) := by
  have he (z : Phase) : Phi (d z • z.1) = T z ^ (-(10 : ℝ)) := by
    rw [Real.rpow_neg (pos_T z).le, Real.rpow_ofNat, show 10 = 2 * 5 by decide,
      pow_mul, T, bracket_sq, Phi, one_div]
  simp only [he]
  apply ((slope_T h).rpow (fun _ => pos_T) (-10)).change
  intro p z
  have ht := pos_T z
  field_simp

private theorem slope_exp (h : Phase) :
    Slope h (fun _ z => Real.exp (1 - W z))
      (fun p z => Real.exp (1 - W z) * -(p.1 * Y h.1 z)) := by
  intro p z
  have he := ((slope_W h p z).const_sub (1 : ℝ)).exp
  simp only [zero_smul, add_zero] at he
  exact he

private def logRate (j : ℕ) (h : Phase) (p : Param) (z : Phase) :=
  (rate h (-2) (-(3 / 4)) z + -10 * tau h p z) + -(p.1 * Y h.1 z) +
    j * (ρ p z * kappa h p z)

private theorem slope_lam_pow (j : ℕ) (h : Phase) :
    Slope h (fun p z => lam p.2 z.1 z.2 ^ j)
      (fun p z => lam p.2 z.1 z.2 ^ j * (j * (ρ p z * kappa h p z))) := by
  have hl := (slope_lam h).rpow pos_lam j
  simp only [Real.rpow_natCast] at hl
  apply hl.change
  intro p z
  have hpos := pos_lam p z
  field_simp

private theorem slope_weight (j : ℕ) (h : Phase) :
    Slope h (fun p z => weight j p.2 z.1 z.2)
      (fun p z => weight j p.2 z.1 z.2 * logRate j h p z) := by
  apply ((((slope_b h).mul (slope_phi h)).mul (slope_exp h)).mul (slope_lam_pow j h)).change
  intro p z
  unfold weight P logRate b d W R
  ring

/- Each expression has an upper bound for its degree and the sum of the
absolute values of its coefficients. A projection onto an arbitrary vector
of length r is counted as r times a normalised projection. -/
private inductive Alg : Coeff → ℕ → ℝ → Prop where
  | c (r : ℝ) : Alg (fun _ _ => r) 0 |r|
  | a : Alg (fun p _ => p.1) 1 1
  | invR : Alg (fun _ z => (R z)⁻¹) 1 1
  | invW : Alg (fun _ z => (W z)⁻¹) 1 1
  | invE : Alg (fun _ z => (E z)⁻¹) 1 1
  | invJ : Alg (fun _ z => (J z)⁻¹) 1 1
  | invT : Alg (fun _ z => (T z)⁻¹) 1 1
  | projV (u : Vel) : Alg (fun _ => H u) 1 ‖u‖
  | projY (u : Vel) : Alg (fun _ => Y u) 1 ‖u‖
  | projX (u : Vel) : Alg (fun _ => X u) 1 ‖u‖
  | delta : Alg δ 1 1
  | rho : Alg ρ 1 1
  | add {a b : Coeff} {m n : ℕ} {A B : ℝ} :
      Alg a m A → Alg b n B → Alg (fun p z => a p z + b p z) (max m n) (A + B)
  | mul {a b : Coeff} {m n : ℕ} {A B : ℝ} :
      Alg a m A → Alg b n B → Alg (fun p z => a p z * b p z) (m + n) (A * B)
  | mono {a : Coeff} {m n : ℕ} {A B : ℝ} :
      Alg a m A → m ≤ n → A ≤ B → Alg a n B

variable {m n : ℕ} {A C : ℝ}

private theorem Alg.nonneg (hf : Alg f n A) : 0 ≤ A := by
  induction hf with
  | add _ _ ih jh => exact add_nonneg ih jh
  | mul _ _ ih jh => exact mul_nonneg ih jh
  | mono _ _ h ih => exact ih.trans h
  | _ => positivity

private theorem Alg.neg (hf : Alg f n A) : Alg (fun p z => -f p z) n A := by
  simpa only [neg_one_mul, abs_neg, abs_one, one_mul, zero_add] using (Alg.c (-1)).mul hf

private theorem Alg.sub (hf : Alg f n A) (hg : Alg g m C) :
    Alg (fun p z => f p z - g p z) (max n m) (A + C) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem Alg.sq (hf : Alg f n A) : Alg (fun p z => f p z ^ 2) (n + n) (A * A) := by
  simpa only [pow_two] using hf.mul hf

private theorem Alg.v (h : Phase) : Alg (fun _ => H h.2) 1 ‖h‖ :=
  (Alg.projV h.2).mono le_rfl (norm_snd_le h)

private theorem Alg.y (h : Phase) : Alg (fun _ => Y h.1) 1 ‖h‖ :=
  (Alg.projY h.1).mono le_rfl (norm_fst_le h)

private theorem Alg.x (h : Phase) : Alg (fun _ => X h.1) 1 ‖h‖ :=
  (Alg.projX h.1).mono le_rfl (norm_fst_le h)

private theorem Alg.dot {w : Vel} (hw : ‖w‖ ≤ ‖h‖) (u : Vel) :
    Alg (fun _ _ => inner ℝ w u) 0 (‖h‖ * ‖u‖) :=
  (Alg.c _).mono le_rfl ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))

private theorem alg_rate (h : Phase) (a c : ℝ) :
    Alg (fun _ => rate h a c) 3 ((|a| + |c|) * ‖h‖) := by
  refine ((Alg.mul (.mul (.v h) (.c a)) .invR).add
    (.mul (.mul (.mul (.v h) .invE) (.c c)) .invJ)).mono (by decide) ?_
  exact le_of_eq (by ring)

private theorem alg_tau (h : Phase) : Alg (tau h) 5 ((7 / 2) * ‖h‖) := by
  refine ((Alg.mul (.sub (.c 1) (.sq .invT)) (alg_rate h 1 (1/4))).add
    (.mul .delta (.x h))).mono (by decide) ?_
  norm_num
  exact le_of_eq (by ring)

private theorem alg_kappa (h : Phase) : Alg (kappa h) 5 (5 * ‖h‖) := by
  refine ((alg_rate h 1 (1/4)).sub (alg_tau h)).mono (by decide) ?_
  norm_num
  linarith only [norm_nonneg h]

private theorem alg_logRate (j : ℕ) (h : Phase) :
    Alg (logRate j h) 6 ((50 + 5 * j) * ‖h‖) := by
  refine ((Alg.add (.add (alg_rate h (-2) (-(3/4))) (.mul (.c (-10)) (alg_tau h)))
    (.neg (.mul .a (.y h)))).add (.mul (.c j) (.mul .rho (alg_kappa h)))).mono
      (by decide) ?_
  norm_num
  linarith only [norm_nonneg h]

/- The derivative increases degree by at most ten. Its coefficient bound
is at most twenty times the old bound times the old degree and the norm
of the direction. The factor of the degree is what makes the product
rule compatible with a single bound for every expression. -/
private theorem Alg.slope (hf : Alg f n A) (h : Phase) :
    ∃ g, Alg g (n + 10) (20 * n * A * ‖h‖) ∧ Slope h f g := by
  induction hf with
  | c r =>
    exact ⟨_, (Alg.c 0).mono (by decide) (by simp), fun _ _ => hasDerivAt_const (0 : ℝ) r⟩
  | a =>
    exact ⟨_, (Alg.c 0).mono (by decide) (by rw [abs_zero]; positivity),
      fun p _ => hasDerivAt_const (0 : ℝ) p.1⟩
  | invR =>
    refine ⟨_, (Alg.mul (.neg (.v h)) (.sq .invR)).mono (by decide) ?_,
      (slope_R h).inv (fun _ => pos_R)⟩
    norm_num
    linarith only [norm_nonneg h]
  | invW =>
    refine ⟨_, (Alg.mul (.neg (.mul .a (.y h))) (.sq .invW)).mono (by decide) ?_,
      (slope_W h).inv (fun _ => pos_W)⟩
    norm_num
    linarith only [norm_nonneg h]
  | invE =>
    refine ⟨_, (Alg.mul (.neg (.v h)) (.sq .invE)).mono (by decide) ?_,
      (slope_E h).inv (fun _ => pos_E)⟩
    norm_num
    linarith only [norm_nonneg h]
  | invJ =>
    refine ⟨_, (Alg.mul (.neg (.mul (.v h) .invE)) (.sq .invJ)).mono (by decide) ?_,
      (slope_J h).inv (fun _ => pos_J)⟩
    norm_num
    linarith only [norm_nonneg h]
  | invT =>
    refine ⟨_, (Alg.mul (.neg (alg_tau h)) .invT).mono (by decide) ?_,
      ((slope_T h).inv (fun _ => pos_T)).change ?_⟩
    · norm_num
      linarith only [norm_nonneg h]
    intro p z
    have ht := pos_T z
    field_simp
  | projV u =>
    refine ⟨_, (Alg.add (.mul (.dot (norm_snd_le h) u) .invR)
      (.mul (.projV u) (.mul (.neg (.v h)) .invR))).mono (by decide) ?_,
      ((slope_inner_v h u).mul ((slope_R h).inv (fun _ => pos_R))).change ?_⟩
    · norm_num
      linarith only [mul_nonneg (norm_nonneg h) (norm_nonneg u)]
    intro p z
    unfold H
    ring
  | projY u =>
    refine ⟨_, (Alg.add (.mul (.mul .a (.dot (norm_fst_le h) u)) .invW)
      (.mul (.projY u) (.mul (.neg (.mul .a (.y h))) .invW))).mono (by decide) ?_,
      ((slope_inner_y h u).mul ((slope_W h).inv (fun _ => pos_W))).change ?_⟩
    · norm_num
      linarith only [mul_nonneg (norm_nonneg h) (norm_nonneg u)]
    intro p z
    unfold Y
    ring
  | projX u =>
    refine ⟨_, (Alg.add (.mul (.projX u) (alg_kappa h))
      (.mul .delta (.dot (norm_fst_le h) u))).mono (by decide) ?_, slope_X h u⟩
    norm_num
    linarith only [mul_nonneg (norm_nonneg h) (norm_nonneg u)]
  | delta =>
    refine ⟨_, (Alg.mul .delta (alg_kappa h)).mono (by decide) ?_, slope_delta h⟩
    norm_num
    linarith only [norm_nonneg h]
  | rho =>
    refine ⟨_, (Alg.mul .rho (.mul (.sub (.c 1) .rho) (alg_kappa h))).mono
      (by decide) ?_, slope_rho h⟩
    norm_num
    linarith only [norm_nonneg h]
  | @add a b m n A B fa fb ih jh =>
    obtain ⟨_, ha, da⟩ := ih
    obtain ⟨_, hb, db⟩ := jh
    refine ⟨_, (ha.add hb).mono (by omega) ?_, da.add db⟩
    rw [mul_add, add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ fa.nonneg) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ fb.nonneg) (norm_nonneg _))
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left _ _)) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right _ _)) (by norm_num)
  | mul fa fb ih jh =>
    obtain ⟨_, ha, da⟩ := ih
    obtain ⟨_, hb, db⟩ := jh
    refine ⟨_, ((ha.mul fb).add (fa.mul hb)).mono (by omega) ?_, da.mul db⟩
    push_cast
    exact le_of_eq (by ring)
  | mono fa hm ha ih =>
    obtain ⟨_, hb, db⟩ := ih
    refine ⟨_, hb.mono (by omega) ?_, db⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)) ha
        fa.nonneg (by positivity)) (norm_nonneg _)
private theorem projection_le (x u : Vel) :
    |inner ℝ x u * (bracket x)⁻¹| ≤ ‖u‖ := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr (bracket_pos x)), ← div_eq_mul_inv,
    div_le_iff₀ (bracket_pos x), mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket x) (norm_nonneg u))

private def Admissible (p : Param) (z : Phase) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.1 * zeta z.1 z.2 ≤ 1

private theorem inv_le {x : ℝ} (hx : 1 ≤ x) : |x⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hx))]
  exact inv_le_one_of_one_le₀ hx

private theorem Alg.bounded (hf : Alg f n A) (p : Param) (z : Phase) (hz : Admissible p z) :
    |f p z| ≤ A := by
  induction hf with
  | c r => exact le_rfl
  | a => exact (abs_of_nonneg hz.1).trans_le hz.2.1
  | invR => exact inv_le (one_le_bracket _)
  | invW => exact inv_le (one_le_bracket _)
  | invE =>
    exact inv_le
      ((one_le_bracket z.2).trans (le_add_of_nonneg_left (Real.exp_pos 1).le))
  | invJ => exact inv_le (one_le_L (pos_R z).le)
  | invT => exact inv_le (one_le_bracket _)
  | projV u => exact projection_le z.2 u
  | projY u => exact projection_le z.1 u
  | projX u =>
    simpa only [real_inner_smul_left, X, T] using projection_le (d z • z.1) u
  | delta =>
    have he : δ p z = p.1 * zeta z.1 z.2 := by
      rw [δ, zeta, div_eq_mul_inv, mul_assoc]
      rfl
    rw [he, abs_of_nonneg (mul_nonneg hz.1 (zeta_pos _ _).le)]
    exact hz.2.2
  | rho =>
    have hn := mul_nonneg p.2.property (zeta_pos z.1 z.2).le
    rw [ρ, abs_of_nonneg (mul_nonneg hn (inv_nonneg.mpr (pos_lam p z).le)),
      ← div_eq_mul_inv, div_le_one (pos_lam p z)]
    exact le_add_of_nonneg_left zero_le_one
  | add _ _ ih jh => exact (abs_add_le _ _).trans (add_le_add ih jh)
  | mul ha _ ih jh =>
    rw [abs_mul]
    exact mul_le_mul ih jh (abs_nonneg _) ha.nonneg
  | mono _ _ h ih => exact ih.trans h

/-- Numerical coefficient for the order-n estimate of the j-th weight
in (2.2). The expression is uniform in the remaining time. -/
def bound (j n : ℕ) : ℝ := (50 + 5 * (j : ℝ) + 200 * (n : ℝ)) ^ n

/-- Nonnegativity of the explicit coefficient. -/
theorem bound_nonneg (j n : ℕ) : 0 ≤ bound j n := by
  unfold bound
  positivity

private theorem expansion_step (j n : ℕ) (u : Fin (n + 1) → Phase) :
    (50 + 5 * (j : ℝ)) * ‖u 0‖ * (bound j n * ∏ i, ‖Fin.tail u i‖) +
      20 * ((10 * n : ℕ) : ℝ) * (bound j n * ∏ i, ‖Fin.tail u i‖) * ‖u 0‖ ≤
      bound j (n + 1) * ∏ i, ‖u i‖ := by
  rw [Fin.prod_univ_succ]
  change _ ≤ bound j (n + 1) * (‖u 0‖ * ∏ i, ‖Fin.tail u i‖)
  let b := 50 + 5 * (j:ℝ) + 200 * (n:ℝ)
  calc
    _ = b ^ (n + 1) * (‖u 0‖ * ∏ i, ‖Fin.tail u i‖) := by
      unfold b bound
      rw [pow_succ]
      push_cast
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold b bound
      refine pow_le_pow_left₀ (by positivity) ?_ _
      gcongr
      omega

private theorem expansion (j : ℕ) {n : ℕ} (u : Fin n → Phase) :
    ∃ f, Alg f (10 * n) (bound j n * ∏ i, ‖u i‖) ∧ ∀ p : Param, ∀ z : Phase,
      iteratedFDeriv ℝ n (fun w : Phase => weight j p.2 w.1 w.2) z (step p ∘ u) =
        weight j p.2 z.1 z.2 * f p z := by
  induction n with
  | zero =>
    refine ⟨_, (Alg.c 1).mono (by decide) (by simp [bound]), fun p z => ?_⟩
    rw [iteratedFDeriv_zero_apply, mul_one]
  | succ n ih =>
    obtain ⟨f, hf, he⟩ := ih (Fin.tail u)
    obtain ⟨g, hg, dg⟩ := hf.slope (u 0)
    let F : Coeff := fun p z => logRate j (u 0) p z * f p z + g p z
    have hF : Alg F (10 * (n + 1)) (bound j (n + 1) * ∏ i, ‖u i‖) :=
      ((Alg.mul (alg_logRate j (u 0)) hf).add hg).mono (by omega) (expansion_step j n u)
    have dF : Slope (u 0) (fun p z => weight j p.2 z.1 z.2 * f p z)
        (fun p z => weight j p.2 z.1 z.2 * F p z) := by
      apply ((slope_weight j (u 0)).mul dg).change
      intro p z
      unfold F
      ring
    refine ⟨F, hF, fun p z => ?_⟩
    have hd : DifferentiableAt ℝ
        (iteratedFDeriv ℝ n (fun w : Phase => weight j p.2 w.1 w.2)) z :=
      ContDiff.differentiable_iteratedFDeriv (m := n) (n := ((n + 1 : ℕ) : ℕ∞ω))
        (by exact_mod_cast Nat.lt_succ_self n)
        ((weight_contDiff j p.2).of_le (by simp)) z
    rw [hd.iteratedFDeriv_succ_apply_left',
      ← (hd.continuousMultilinear_apply_const (Fin.tail (step p ∘ u))).lineDeriv_eq_fderiv]
    change lineDeriv ℝ (fun x => iteratedFDeriv ℝ n
      (fun w : Phase => weight j p.2 w.1 w.2) x (step p ∘ Fin.tail u)) z (step p (u 0)) = _
    simp_rw [he]
    exact (dF p z).deriv

/-- The order-n derivative along directions contracted by any admissible
frozen scale is bounded with the explicit coefficient `bound j n`. -/
theorem weight_frozen_bound (j : ℕ) {n : ℕ} (u : Fin n → Phase)
    {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (ha1 : a ≤ 1) (z : Phase)
    (hz : a * zeta z.1 z.2 ≤ 1) :
    |iteratedFDeriv ℝ n (fun w : Phase => weight j s w.1 w.2) z
      (fun i => (a • (u i).1, (u i).2))| ≤
      (bound j n * ∏ i, ‖u i‖) * weight j s z.1 z.2 := by
  obtain ⟨f, hf, he⟩ := expansion j u
  let p : Param := (a, ⟨s, hs⟩)
  change |iteratedFDeriv ℝ n (fun w : Phase => weight j p.2 w.1 w.2) z (step p ∘ u)| ≤ _
  rw [he p z, abs_mul, abs_of_pos (weight_pos j hs _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hf.bounded p z ⟨ha, ha1, hz⟩) (weight_pos j hs _ _).le

/-- At a frozen length a, the derivative in any fixed list of normalised
directions is bounded by a constant times the original commuted weight.
The constant is independent of a, s and the base point. -/
theorem weight_fixed_derivatives (j : ℕ) {n : ℕ} (u : Fin n → Phase) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s a : ℝ), 0 ≤ s → 0 ≤ a → a ≤ 1 → ∀ z : Phase,
      a * zeta z.1 z.2 ≤ 1 →
      |iteratedFDeriv ℝ n (fun w : Phase => weight j s w.1 w.2) z
        (fun i => (a • (u i).1, (u i).2))| ≤ C * weight j s z.1 z.2 :=
  ⟨_, mul_nonneg (bound_nonneg j n) (Finset.prod_nonneg fun _ _ => norm_nonneg _),
    fun _ _ hs ha ha1 z hz => weight_frozen_bound j u hs ha ha1 z hz⟩

end WeightAlgebra
end Landau
