module

public import Landau.Data.Analytic
public import Landau.Data.Coordinates
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic derivatives of the localisation scale

Section 2, before (2.2) (`eq:weight`). At a fixed length a we differentiate
in directions (a h₁,h₂). The normalised vectors v/R and ζy, the reciprocals
of R, e+R and L(R), and the factor aζ satisfy a closed smooth system.
On taking a = 1/ζ at the point of evaluation these variables all lie in
a compact ball. Undoing the rescaling costs exactly one ζ per spatial
derivative, even when ζ is small.
-/

@[expose] public section
noncomputable section

open scoped ContDiff RealInnerProductSpace
open Metric

namespace Landau

attribute [local fun_prop] ContDiff.inner

namespace LogWeights

private abbrev State := (Vel × ℝ × ℝ) × (ℝ × Vel × ℝ)
private def R (q : Phase) := bracket q.2
private def E (q : Phase) := Real.exp 1 + R q
private def J (q : Phase) := L (R q)
private def d (q : Phase) := D (R q)
private def T (q : Phase) := bracket (d q • q.1)
private def Z (q : Phase) := zeta q.1 q.2

private def state (a : ℝ) (q : Phase) : State :=
  (((R q)⁻¹ • q.2, (R q)⁻¹, (E q)⁻¹), ((J q)⁻¹, Z q • q.1, a * Z q))

private def step (a : ℝ) (h : Phase) : Phase := (a • h.1, h.2)

private def radial (h : Phase) (x : State) := ⟪x.1.1, h.2⟫
private def rate (h : Phase) (b c : ℝ) (x : State) :=
  radial h x * b * x.1.2.1 + radial h x * x.1.2.2 * c * x.2.1
private def tau (h : Phase) (x : State) :=
  ⟪x.2.2.1, x.2.2.2 • h.1 + rate h 1 (1/4) x • x.2.2.1⟫
private def kappa (h : Phase) (x : State) := rate h 1 (1/4) x - tau h x

private theorem pos_R (q : Phase) : 0 < R q := bracket_pos _
private theorem pos_E (q : Phase) : 0 < E q := add_pos (Real.exp_pos _) (pos_R q)
private theorem pos_J (q : Phase) : 0 < J q := L_pos (pos_R q).le
private theorem pos_T (q : Phase) : 0 < T q := bracket_pos _

private theorem line (v w : Vel) : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v

private theorem bracket_line {f : ℝ → Vel} {v : Vel} (hf : HasDerivAt f v 0) :
    HasDerivAt (fun t => bracket (f t)) (⟪f 0,v⟫ / bracket (f 0)) 0 := by
  have h := (hf.norm_sq.const_add (1 : ℝ)).sqrt (by positivity)
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

private theorem R_line (a : ℝ) (q h : Phase) :
    HasDerivAt (fun t : ℝ => R (q + t • step a h)) (radial h (state a q)) 0 := by
  have hR := bracket_line (line q.2 h.2)
  simp only [zero_smul, add_zero] at hR
  rw [radial, state, real_inner_smul_left, R, ← div_eq_inv_mul]
  exact hR

private theorem E_line (a : ℝ) (q h : Phase) :
    HasDerivAt (fun t : ℝ => E (q + t • step a h)) (radial h (state a q)) 0 :=
  (R_line a q h).const_add _

private theorem J_line (a : ℝ) (q h : Phase) :
    HasDerivAt (fun t : ℝ => J (q + t • step a h))
      (radial h (state a q) * (E q)⁻¹) 0 := by
  simpa only [zero_smul, add_zero, div_eq_mul_inv] using!
    (E_line a q h).log (pos_E _).ne'

private theorem powers_line (a : ℝ) (q h : Phase) (b c : ℝ) :
    let f := fun z => R z ^ b * J z ^ c
    HasDerivAt (fun t : ℝ => f (q + t • step a h))
      (f q * rate h b c (state a q)) 0 := by
  have hR := (R_line a q h).rpow_const (p := b) (.inl (pos_R _).ne')
  have hJ := (J_line a q h).rpow_const (p := c) (.inl (pos_J _).ne')
  have hp := hR.fun_mul hJ
  simp only [zero_smul, add_zero] at hp
  refine hp.congr_deriv ?_
  rw [Real.rpow_sub_one (pos_R q).ne', Real.rpow_sub_one (pos_J q).ne']
  simp only [rate, state, div_eq_mul_inv]
  ring

private theorem D_line (a : ℝ) (q h : Phase) :
    HasDerivAt (fun t : ℝ => d (q + t • step a h))
      (d q * rate h 1 (1/4) (state a q)) 0 := by
  simpa only [Real.rpow_one] using! powers_line a q h 1 (1/4)

private theorem B_line (a : ℝ) (q h : Phase) :
    HasDerivAt (fun t : ℝ => B (R (q + t • step a h)))
      (B (R q) * rate h (-2) (-(3/4)) (state a q)) 0 := by
  have he (z : Phase) : R z ^ (-(2 : ℝ)) * J z ^ (-(3/4) : ℝ) = B (R z) := by
    rw [Real.rpow_neg (pos_R z).le, Real.rpow_neg (pos_J z).le,
      Real.rpow_two, ← mul_inv, ← one_div]
    rfl
  simpa only [he] using powers_line a q h (-2) (-(3/4))

private theorem T_line (a : ℝ) (q h : Phase) :
    HasDerivAt (fun t : ℝ => T (q + t • step a h))
      (T q * tau h (state a q)) 0 := by
  have ht := bracket_line ((D_line a q h).fun_smul (line q.1 (a • h.1)))
  simp only [zero_smul, add_zero] at ht
  refine ht.congr_deriv ?_
  change ⟪d q • q.1, d q • a • h.1 + (d q * rate h 1 (1/4) (state a q)) • q.1⟫ /
    T q = T q * ⟪Z q • q.1, (a * Z q) • h.1 + rate h 1 (1/4) (state a q) • Z q • q.1⟫
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
    show Z q = d q / T q by rfl]
  have hp := pos_T q
  field_simp

private theorem Z_line (a : ℝ) (q h : Phase) :
    HasDerivAt (fun t : ℝ => Z (q + t • step a h))
      (Z q * kappa h (state a q)) 0 := by
  have hz := (D_line a q h).fun_div (T_line a q h) (pos_T _).ne'
  simp only [zero_smul, add_zero] at hz
  refine hz.congr_deriv ?_
  rw [kappa, show Z q = d q / T q by rfl]
  have hp := pos_T q
  field_simp

/- The vector field in the six compactified variables has no denominators. -/
private def flow (h : Phase) (x : State) : State :=
  ((x.1.2.1 • h.2 + (-radial h x * x.1.2.1) • x.1.1,
    -radial h x * x.1.2.1 ^ 2, -radial h x * x.1.2.2 ^ 2),
    (-(radial h x * x.1.2.2) * x.2.1 ^ 2,
      x.2.2.2 • h.1 + kappa h x • x.2.2.1, x.2.2.2 * kappa h x))


private theorem flow_smooth (h : Phase) : ContDiff ℝ ∞ (flow h) := by
  unfold flow kappa tau rate radial
  fun_prop

private theorem state_line (a : ℝ) (q h : Phase) :
    HasDerivAt (fun t : ℝ => state a (q + t • step a h))
      (flow h (state a q)) 0 := by
  have hr := (R_line a q h).fun_inv (pos_R _).ne'
  have he := (E_line a q h).fun_inv (pos_E _).ne'
  have hj := (J_line a q h).fun_inv (pos_J _).ne'
  have hv := hr.fun_smul (line q.2 h.2)
  have hx := (Z_line a q h).fun_smul (line q.1 (a • h.1))
  have ha := (Z_line a q h).const_mul a
  simp only [zero_smul, add_zero, div_eq_mul_inv, ← inv_pow] at hr he hj hv hx
  refine (hv.prodMk (hr.prodMk he)).prodMk (hj.prodMk (hx.prodMk ha)) |>.congr_deriv ?_
  simp only [flow, state, smul_smul, sq, Prod.mk.injEq, true_and, and_true]
  constructor
  · rw [mul_assoc]
  · constructor
    · rw [mul_comm (Z q) a, mul_comm (Z q) (kappa _ _)]
    · rw [mul_assoc]

private theorem inv_bound {r : ℝ} (hr : 1 ≤ r) : ‖r⁻¹‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hr))]
  exact inv_le_one_of_one_le₀ hr

private theorem normalized_bound (v : Vel) : ‖(bracket v)⁻¹ • v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (bracket_pos v)),
    inv_mul_le_iff₀ (bracket_pos v), mul_one]
  exact norm_le_bracket v

private theorem state_mem (a : ℝ) (q : Phase) (ha : |a * Z q| ≤ 1) :
    state a q ∈ closedBall (0 : State) 1 := by
  rw [mem_closedBall, dist_zero_right]
  simp only [state, Prod.norm_def, max_le_iff]
  refine ⟨⟨normalized_bound _, inv_bound (one_le_bracket _), inv_bound ?_⟩,
    inv_bound (one_le_L (pos_R q).le), ?_, Real.norm_eq_abs _ ▸ ha⟩
  · exact (one_le_bracket q.2).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · rw [show Z q = d q / T q by rfl, div_eq_inv_mul, mul_smul]
    exact normalized_bound _

/- Once the first derivative is represented, further derivatives act on
the coefficient F by the vector fields above. -/
private def Form (f : ℝ → Phase → ℝ) : Prop :=
  ∃ F : State → ℝ, ContDiff ℝ ∞ F ∧ ∀ a q, f a q = F (state a q)

private def First (f : Phase → ℝ) : Prop :=
  ∀ h : Phase, ∃ F : State → ℝ, ContDiff ℝ ∞ F ∧ ∀ a q,
    HasDerivAt (fun t : ℝ => f (q + t • step a h)) (F (state a q)) 0

private theorem step_dir (a : ℝ) (u : Direction) : step a (dir 1 u) = dir a u := by
  simp only [step, dir]
  split <;> simp

private theorem Form.derivative {f : ℝ → Phase → ℝ} (hf : Form f)
    (hs : ∀ a, ContDiff ℝ ∞ (f a)) (u : Direction) :
    Form (fun a => Bernstein.directional (dir a u) (f a)) := by
  obtain ⟨F,hF,he⟩ := hf
  refine ⟨fun x => fderiv ℝ F x (flow (dir 1 u) x),
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply (flow_smooth _), fun a q => ?_⟩
  have hd := (hF.differentiable (by simp) (state a q)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (state_line a q (dir 1 u)) (by simp)
  dsimp only
  rw [Bernstein.directional, ← ((hs a).differentiable (by simp) q).lineDeriv_eq_fderiv,
    lineDeriv]
  simp_rw [he, ← step_dir a u]
  exact hd.deriv

private theorem mixed_form {f : Phase → ℝ} (hs : ContDiff ℝ ∞ f) (hf : First f)
    {n : ℕ} (I : Word (n+1)) : Form (fun a => mixed I a f) := by
  induction n with
  | zero =>
    obtain ⟨u,J,rfl⟩ := Bernstein.exists_prepend I
    obtain ⟨F,hF,hd⟩ := hf (dir 1 u)
    refine ⟨F,hF,fun a q => ?_⟩
    dsimp only
    rw [Bernstein.mixed_cons u J a hs, Bernstein.mixed_zero, Bernstein.directional,
      ← (hs.differentiable (by simp) q).lineDeriv_eq_fderiv, ← step_dir a u]
    exact (hd a q).deriv
  | succ n ih =>
    obtain ⟨u,J,rfl⟩ := Bernstein.exists_prepend I
    simp_rw [Bernstein.mixed_cons u J _ hs]
    exact (ih J).derivative (fun a => Bernstein.mixed_smooth J a hs) u

private theorem Form.bound {f : ℝ → Phase → ℝ} (hf : Form f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a q, |a * Z q| ≤ 1 → |f a q| ≤ C := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : State) 1).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun a q ha => ?_⟩
  rw [he, ← Real.norm_eq_abs]
  exact (hC _ (state_mem a q ha)).trans (le_max_right _ _)

private theorem frozen_bound {f : Phase → ℝ} (hs : ContDiff ℝ ∞ f) (hf : First f)
    {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Word n) a q, |a * Z q| ≤ 1 → |mixed I a f q| ≤ C := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    choose C hC h using fun I : Word (n+1) => (mixed_form hs hf I).bound
    refine ⟨∑ I, C I, Finset.sum_nonneg (fun i _ => hC i), fun I a q ha =>
      (h I a q ha).trans ?_⟩
    exact Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ I)

private theorem spatial_bound {f : Phase → ℝ} (hs : ContDiff ℝ ∞ f) (hf : First f)
    {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Word n) q, |mixed I 1 f q| ≤ C * Z q ^ wCount I := by
  obtain ⟨C,hC,h⟩ := frozen_bound hs hf hn
  refine ⟨C,hC,fun I q => ?_⟩
  have hz : 0 < Z q := zeta_pos _ _
  have hu := h I (Z q)⁻¹ q (by rw [inv_mul_cancel₀ hz.ne', abs_one])
  rw [Bernstein.mixed_eq_pow, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hz) _),
    inv_pow, inv_mul_le_iff₀ (pow_pos hz _), mul_comm (Z q ^ wCount I)] at hu
  exact hu

/- For velocity functions the projection to the second component
annihilates every spatial letter. The frozen length zero suffices. -/
private theorem velocity_bound {f : Vel → ℝ} (hs : ContDiff ℝ ∞ f)
    (hf : First (fun q => f q.2)) {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖iteratedFDeriv ℝ n f v‖ ≤ C := by
  let π := ContinuousLinearMap.snd ℝ Vel Vel
  let ι := ContinuousLinearMap.inr ℝ Vel Vel
  have hp := hs.comp π.contDiff
  obtain ⟨C,hC,h⟩ := frozen_bound hp hf hn
  have he (I : Word n) (q : Phase) : mixed I 1 (f ∘ π) q = mixed I 0 (f ∘ π) q := by
    unfold mixed
    rw [π.iteratedFDeriv_comp_right hs q (by simp)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_apply]
    congr 1
    funext i
    simp only [dir]
    split <;> rfl
  refine ⟨6^n * C, by positivity, fun v => ?_⟩
  change ‖iteratedFDeriv ℝ n ((f ∘ π) ∘ ι) v‖ ≤ _
  rw [ι.iteratedFDeriv_comp_right hp v (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [ι, ContinuousLinearMap.norm_inr, Finset.prod_const_one, mul_one]
  refine norm_iteratedFDeriv_le_of_mixed fun I => ?_
  rw [he]
  exact h I 0 _ (by simp)

private theorem first_log {f : Phase → ℝ} (hf : ∀ q, 0 < f q) (g : Phase → State → ℝ)
    (hs : ∀ h, ContDiff ℝ ∞ (g h))
    (hd : ∀ (a : ℝ) (q h : Phase), HasDerivAt (fun t : ℝ => f (q + t • step a h))
      (f q * g h (state a q)) 0) :
    First (fun q => Real.log (f q)) := by
  refine fun h => ⟨g h, hs h, fun a q => ?_⟩
  have hl := (hd a q h).log (hf _).ne'
  simp only [zero_smul, add_zero, mul_div_cancel_left₀ _ (hf q).ne'] at hl
  exact hl

private theorem logT_smooth : ContDiff ℝ ∞ (fun q => Real.log (T q)) := by
  have ht : ContDiff ℝ ω T :=
    bracket_contDiff.comp ((D_bracket_contDiff.comp contDiff_snd).smul contDiff_fst)
  exact (ht.log (fun q => (pos_T q).ne')).of_le (by simp)

end LogWeights

open LogWeights

/-- All positive-order components of the logarithmic bracket in §2.
A letter of a word at unit scale is either Z or an ordinary spatial
derivative, so `wCount I` is precisely the spatial order. -/
theorem log_scaled_bracket_mixed_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Word n) (q : Phase),
      |mixed I 1 (fun z => Real.log (bracket (D (bracket z.2) • z.1))) q| ≤
        C * zeta q.1 q.2 ^ wCount I := by
  apply spatial_bound logT_smooth _ hn
  exact first_log pos_T tau (by intro h; unfold tau rate radial; fun_prop) T_line

/-- The same estimate holds for the logarithm of ζ. The constant depends
only on the total order and is uniform over all orderings of the letters. -/
theorem log_zeta_mixed_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Word n) (q : Phase),
      |mixed I 1 (fun z => Real.log (zeta z.1 z.2)) q| ≤ C * zeta q.1 q.2 ^ wCount I := by
  have hs := zeta_contDiff.log (fun _ => (zeta_pos _ _).ne')
  apply spatial_bound (hs.of_le (by simp)) _ hn
  exact first_log (f := Z) (fun _ => zeta_pos _ _) kappa
    (by intro h; unfold kappa tau rate radial; fun_prop) Z_line

/-- The logarithmic amplitude has bounded derivatives of every positive order. -/
theorem log_B_deriv_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v,
      ‖iteratedFDeriv ℝ n (fun w => Real.log (B (bracket w))) v‖ ≤ C := by
  have hs := B_bracket_contDiff.log (fun _ => (B_pos (bracket_pos _)).ne')
  apply velocity_bound (hs.of_le (by simp)) _ hn
  exact first_log (f := fun q => B (R q)) (fun _ => B_pos (pos_R _))
    (fun h => rate h (-2) (-(3/4))) (by intro h; unfold rate radial; fun_prop) B_line

/-- The logarithm of the reciprocal width has uniformly bounded positive-order derivatives. -/
theorem log_D_deriv_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v,
      ‖iteratedFDeriv ℝ n (fun w => Real.log (D (bracket w))) v‖ ≤ C := by
  have hs := D_bracket_contDiff.log (fun _ => (D_pos (bracket_pos _)).ne')
  apply velocity_bound (hs.of_le (by simp)) _ hn
  exact first_log (f := d) (fun _ => D_pos (pos_R _))
    (fun h => rate h 1 (1/4)) (by intro h; unfold rate radial; fun_prop) D_line

/-- Uniform bounds on all positive-order spatial derivatives of ⟨y⟩. -/
theorem bracket_deriv_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ n bracket y‖ ≤ C := by
  apply velocity_bound (bracket_contDiff.of_le (by simp)) _ hn
  exact fun h => ⟨radial h, by unfold radial; fun_prop, fun a q => R_line a q h⟩

end Landau
