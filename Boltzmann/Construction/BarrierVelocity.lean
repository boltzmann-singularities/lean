module

public import Boltzmann.Construction.Barrier
public import Boltzmann.Geometry.Basic
public import Boltzmann.Geometry.Velocity

/-!
# Velocity derivatives of the exponential barrier

For (4.7) `eq:principal` and the first contact comparison in §6 we need the
velocity derivative estimates for the barrier and its square on an entire
small-jump ball. We compute derivatives of the logarithm of the shape along
arbitrary velocity lines, recover the full Fréchet Hessian and bound it using
both length scales V and H.

Main declarations
* `W_small_jump`
* `barrier_gradient`
* `barrier_hessian`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Geometry Set
open scoped ContDiff

/-- Logarithm of the velocity-dependent part of the barrier. -/
def barrierShape (p η κ t : ℝ) (x v : Vel) : ℝ :=
  Real.log (bracket v) * (-p) + Real.log (H t x v) * (-m p) + κ * phi η t x v

/-- First directional derivative of the logarithm of a bracket. -/
def logBracketSlope (v a : Vel) : ℝ := component v a / bracket v

/-- Mixed second derivative of the logarithm of a bracket. -/
def logBracketMixed (v a b : Vel) : ℝ :=
  (componentSlope v a b * bracket v - component v a * component v b) / bracket v ^ 2

/-- First derivative of the logarithmic shape. -/
def barrierSlope (p η κ t : ℝ) (x v a : Vel) : ℝ :=
  logBracketSlope v a * (-p) +
    logBracketSlope (Y t x v) ((1 - t) • a) * (-m p) + κ * phiSlope η t x v a

/-- Mixed second derivative of the logarithmic shape. -/
def barrierMixed (p η κ t : ℝ) (x v a b : Vel) : ℝ :=
  logBracketMixed v a b * (-p) +
    logBracketMixed (Y t x v) ((1 - t) • a) ((1 - t) • b) * (-m p) +
      κ * phiMixed η t x v a b

/-- Logarithmic form of an arbitrary power of the full barrier. -/
theorem barrier_pow_eq (p η M K ε t : ℝ) (x v : Vel) (j : ℕ) :
    barrier p η M K ε t x v ^ j =
      (M * ε) ^ j * Real.exp ((j : ℝ) * barrierShape p η (K * ε) t x v) := by
  rw [Real.exp_nat_mul, barrierShape, Real.exp_add, Real.exp_add,
    ← Real.rpow_def_of_pos (bracket_pos _), ← Real.rpow_def_of_pos (show 0 < H t x v from bracket_pos _)]
  rw [barrier, W, ← mul_pow]
  simp only [mul_assoc]

/-- Velocity analyticity at every time, including the focus. -/
theorem barrier_velocity_contDiff (p η M K ε t : ℝ) (x : Vel) (j : ℕ) :
    ContDiff ℝ ω (fun v => barrier p η M K ε t x v ^ j) := by
  have hY : ContDiff ℝ ω (Y t x) := by unfold Y; fun_prop
  have hW : ContDiff ℝ ω (W p t x) :=
    (bracket_rpow_contDiff (-p)).mul ((bracket_rpow_contDiff (-m p)).comp hY)
  exact ((contDiff_const.mul hW).mul
    (contDiff_const.mul (phi_velocity_contDiff η t x)).exp).pow j

variable {g : ℝ → Vel} {b : Vel} {r : ℝ}

/-- Derivative of the velocity part along a curve. -/
theorem hasDerivAt_logBracket (hg : HasDerivAt g b r) :
    HasDerivAt (fun s => Real.log (bracket (g s))) (logBracketSlope (g r) b) r :=
  (hasDerivAt_bracket hg).log (bracket_pos _).ne'

/-- Derivative of its first derivative along a second curve. -/
theorem hasDerivAt_logBracketSlope (hg : HasDerivAt g b r) (a : Vel) :
    HasDerivAt (fun s => logBracketSlope (g s) a) (logBracketMixed (g r) a b) r :=
  (hasDerivAt_component hg a).div (hasDerivAt_bracket hg) (bracket_pos _).ne'

/-- Chain rule for the logarithmic shape on a velocity curve. -/
theorem hasDerivAt_barrierShape (hg : HasDerivAt g b r) (p η κ t : ℝ) (x : Vel) :
    HasDerivAt (fun s => barrierShape p η κ t x (g s)) (barrierSlope p η κ t x (g r) b) r := by
  have hY : HasDerivAt (fun s => Y t x (g s)) ((1 - t) • b) r :=
    (hg.const_smul (1 - t)).const_add x
  have hφ := ((phi_velocity_contDiff η t x).differentiable
    (by simp) (g r)).hasFDerivAt.comp_hasDerivAt r hg
  rw [fderiv_phi_apply] at hφ
  exact (((hasDerivAt_logBracket hg).mul_const (-p)).add
    ((hasDerivAt_logBracket hY).mul_const (-m p))).add (hφ.const_mul κ)

/-- Chain rule for the directional derivative of the logarithmic shape. -/
theorem hasDerivAt_barrierSlope (hg : HasDerivAt g b r) (p η κ t : ℝ) (x a : Vel) :
    HasDerivAt (fun s => barrierSlope p η κ t x (g s) a)
      (barrierMixed p η κ t x (g r) a b) r := by
  have hY : HasDerivAt (fun s => Y t x (g s)) ((1 - t) • b) r :=
    (hg.const_smul (1 - t)).const_add x
  have hφ := ((((phi_velocity_contDiff η t x).fderiv_right
    (m := 1) (by simp)).differentiable (by simp) (g r)).hasFDerivAt.comp_hasDerivAt
      r hg).clm_apply (hasDerivAt_const r a)
  simp only [Function.comp_def, map_zero, add_zero, fderiv_phi_apply,
    fderiv_fderiv_phi_apply] at hφ
  exact (((hasDerivAt_logBracketSlope hg a).mul_const (-p)).add
    ((hasDerivAt_logBracketSlope hY ((1 - t) • a)).mul_const (-m p))).add (hφ.const_mul κ)

/-- Exact product rule for a power of the barrier on a velocity curve. -/
theorem hasDerivAt_barrier_pow (hg : HasDerivAt g b r) (p η M K ε t : ℝ) (x : Vel) (j : ℕ) :
    HasDerivAt (fun s => barrier p η M K ε t x (g s) ^ j)
      (barrier p η M K ε t x (g r) ^ j * (j * barrierSlope p η (K * ε) t x (g r) b)) r := by
  simp only [barrier_pow_eq]
  have h := (((hasDerivAt_barrierShape hg p η (K * ε) t x).const_mul (j : ℝ)).exp).const_mul
    ((M * ε) ^ j)
  rwa [← mul_assoc] at h

private theorem derivative_vline (v a : Vel) : HasDerivAt (fun r : ℝ => v + r • a) a 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add v

/-- First Fréchet derivative of the barrier power applied to a vector. -/
theorem fderiv_barrier_pow (p η M K ε t : ℝ) (x v a : Vel) (j : ℕ) :
    fderiv ℝ (fun w => barrier p η M K ε t x w ^ j) v a =
      barrier p η M K ε t x v ^ j * (j * barrierSlope p η (K * ε) t x v a) := by
  have hd := (barrier_velocity_contDiff p η M K ε t x j).differentiable (by simp) v
  have hl := derivative_vline v a
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h₂ := hasDerivAt_barrier_pow hl p η M K ε t x j
  simp only [zero_smul, add_zero] at h₂
  exact h₁.unique h₂

/-- Full velocity Hessian of the barrier power on two independent vectors. -/
theorem fderiv_fderiv_barrier_pow (p η M K ε t : ℝ) (x v a b : Vel) (j : ℕ) :
    fderiv ℝ (fderiv ℝ (fun w => barrier p η M K ε t x w ^ j)) v b a =
      barrier p η M K ε t x v ^ j *
        ((j * barrierSlope p η (K * ε) t x v b) * (j * barrierSlope p η (K * ε) t x v a) +
          j * barrierMixed p η (K * ε) t x v a b) := by
  have hd := ((barrier_velocity_contDiff p η M K ε t x j).fderiv_right
    (m := 1) (by simp)).differentiable (by simp) v
  have hl := derivative_vline v b
  have h₁ := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).clm_apply
    (hasDerivAt_const 0 a)
  have h₂ := (hasDerivAt_barrier_pow hl p η M K ε t x j).mul
    ((hasDerivAt_barrierSlope hl p η (K * ε) t x a).const_mul (j : ℝ))
  simp only [Function.comp_def, map_zero, add_zero, fderiv_barrier_pow] at h₁
  simp only [zero_smul, add_zero] at h₂
  exact (h₁.unique h₂).trans (by ring)

/-- Scale invariant bound for the first derivative of a log bracket. -/
theorem abs_logBracketSlope (v a : Vel) :
    |logBracketSlope v a| ≤ ‖a‖ / bracket v := by
  rw [logBracketSlope, abs_div, abs_of_pos (bracket_pos _)]
  exact div_le_div_of_nonneg_right (abs_component_le v a) (bracket_pos _).le

/-- Scale invariant bound for the second derivative of a log bracket. -/
theorem abs_logBracketMixed (v a b : Vel) :
    |logBracketMixed v a b| ≤ 3 * (‖a‖ / bracket v) * (‖b‖ / bracket v) := by
  have hv := bracket_pos v
  rw [logBracketMixed, abs_div, abs_of_nonneg (sq_nonneg (bracket v))]
  apply (div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)).trans
  rw [abs_mul, abs_mul, abs_of_pos hv]
  refine (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (abs_componentSlope_le v a b) hv.le)
    (mul_le_mul (abs_component_le v a) (abs_component_le v b) (abs_nonneg _) (norm_nonneg _)))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

/-- Constant for the local gradient of the logarithmic barrier. -/
def barrierSlopeBound (p : ℝ) : ℝ := 2 * |p| + 4 * |m p| + 6

/-- Constant for the local Hessian of the logarithmic barrier. -/
def barrierMixedBound (p : ℝ) : ℝ := 12 * |p| + 48 * |m p| + 40

variable {p η κ M K ε t : ℝ} {x v w : Vel}

/-- Both derivative scales on the ball used in the proof of `eq:principal`. -/
theorem derivative_scales (ht : |1 - t| ≤ 1) (hw : ‖w - v‖ ≤ L x v / 16) (a : Vel) :
    ‖a‖ / bracket w ≤ 2 * (‖a‖ / L x v) ∧
    ‖(1 - t) • a‖ / H t x w ≤ 4 * (‖a‖ / L x v) := by
  obtain ⟨h₁, _, h₂, _⟩ := small_jump ht hw
  rw [add_sub_cancel] at h₁ h₂
  have hV : L x v ≤ 2 * bracket w := by linarith only [L_le_V x v, h₁, bracket_pos v]
  have hH : |1 - t| * L x v ≤ 4 * H t x w := by
    linarith only [u_mul_L_le ht x v, h₂, (show 0 < H t x v from bracket_pos _)]
  have hL := L_pos x v
  have hb := bracket_pos w
  have hk : 0 < H t x w := bracket_pos _
  rw [norm_smul, Real.norm_eq_abs]
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hV (norm_nonneg a)]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hH (norm_nonneg a)]

/-- First derivative bound for the logarithmic shape, with the centre
of the ball supplying the denominator throughout. -/
theorem abs_barrierSlope (hη₀ : 0 ≤ η) (hη : η < 1) (hκ : |κ| ≤ 1)
    (ht : |1 - t| ≤ 1) (hw : ‖w - v‖ ≤ L x v / 16) (p : ℝ) (a : Vel) :
    |barrierSlope p η κ t x w a| ≤ barrierSlopeBound p * (‖a‖ / L x v) := by
  obtain ⟨h₁, h₂⟩ := derivative_scales ht hw a
  have hφ := (abs_phiSlope_le hη₀ hη t x w a).trans_eq
    (show 3 / bracket w * ‖a‖ = 3 * (‖a‖ / bracket w) by ring)
  unfold barrierSlope barrierSlopeBound
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul, abs_neg]
  have h₃ := mul_le_mul_of_nonneg_right ((abs_logBracketSlope w a).trans h₁) (abs_nonneg p)
  have h₄ := mul_le_mul_of_nonneg_right ((abs_logBracketSlope _ _).trans h₂) (abs_nonneg (m p))
  have h₅ := (mul_le_of_le_one_left (abs_nonneg _) hκ).trans hφ
  linarith only [h₃, h₄, h₅, h₁]

/-- Mixed derivative bound for the logarithmic shape on the small-jump ball. -/
theorem abs_barrierMixed (hη₀ : 0 ≤ η) (hη : η < 1) (hκ : |κ| ≤ 1)
    (ht : |1 - t| ≤ 1) (hw : ‖w - v‖ ≤ L x v / 16) (p : ℝ) (a b : Vel) :
    |barrierMixed p η κ t x w a b| ≤
      barrierMixedBound p * (‖a‖ / L x v) * (‖b‖ / L x v) := by
  have hL := L_pos x v
  have hV := bracket_pos w
  have hH : 0 < H t x w := bracket_pos _
  obtain ⟨h₁, h₂⟩ := derivative_scales ht hw a
  obtain ⟨h₃, h₄⟩ := derivative_scales ht hw b
  have hV' := mul_le_mul h₁ h₃ (by positivity) (by positivity)
  have hH' := mul_le_mul h₂ h₄ (by positivity) (by positivity)
  have hφ := (abs_phiMixed_le hη₀ hη t x w a b).trans_eq
    (show 10 / bracket w ^ 2 * ‖b‖ * ‖a‖ =
      10 * (‖a‖ / bracket w * (‖b‖ / bracket w)) by ring)
  have hφ' := (mul_le_of_le_one_left (abs_nonneg _) hκ).trans hφ
  have h₅ := mul_le_mul_of_nonneg_right (abs_logBracketMixed w a b) (abs_nonneg p)
  have h₆ := mul_le_mul_of_nonneg_right
    (abs_logBracketMixed (Y t x w) ((1 - t) • a) ((1 - t) • b)) (abs_nonneg (m p))
  unfold barrierMixed barrierMixedBound
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul, abs_neg]
  unfold H at hH'
  linarith only [h₅, h₆, hφ', hV', mul_le_mul_of_nonneg_right hV' (abs_nonneg p),
    mul_le_mul_of_nonneg_right hH' (abs_nonneg (m p))]

/-- Local comparison constant for the unmodified barrier. -/
def localWeightBound (p : ℝ) : ℝ := (1 / 2 : ℝ) ^ (-p) * (1 / 2 : ℝ) ^ (-m p)

/-- Uniform bound for the ratio of envelopes inside a small-jump ball. -/
theorem W_small_jump (hp : 0 ≤ p) (ht : |1 - t| ≤ 1) (hw : ‖w - v‖ ≤ L x v / 16) :
    W p t x w ≤ localWeightBound p * W p t x v := by
  obtain ⟨h₁, _, h₂, _⟩ := small_jump ht hw
  rw [add_sub_cancel] at h₁ h₂
  have hV := bracket_pos v
  have hH : 0 < H t x v := bracket_pos _
  have hV' : 1 / 2 * bracket v ≤ bracket w := by linarith only [h₁, hV]
  have hH' : 1 / 2 * H t x v ≤ H t x w := by linarith only [h₂, hH]
  have hm : 0 ≤ m p := by unfold m; linarith
  have h₃ := Real.rpow_le_rpow_of_nonpos (by positivity) hV' (neg_nonpos.mpr hp)
  have h₄ := Real.rpow_le_rpow_of_nonpos (by positivity) hH' (neg_nonpos.mpr hm)
  rw [Real.mul_rpow (by norm_num) hV.le] at h₃
  rw [Real.mul_rpow (by norm_num) hH.le] at h₄
  exact (mul_le_mul h₃ h₄ (Real.rpow_nonneg (bracket_pos _).le _) (by positivity)).trans_eq
    (by unfold localWeightBound W; ring)

/-- Uniform bound for the ratio of exponential barriers inside a small-jump ball. -/
theorem barrier_small_jump (hp : 0 ≤ p) (hη : η < 1) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hsmall : K * ε ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 2) (hw : ‖w - v‖ ≤ L x v / 16) :
    barrier p η M K ε t x w ≤
      (Real.exp 9 * localWeightBound p) * barrier p η M K ε t x v := by
  have ht' : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h₁ := (barrier_bounds hη hM hε hK hsmall ht p x w).2
  have h₂ := (barrier_bounds hη hM hε hK hsmall ht p x v).1
  have h₃ := W_small_jump hp ht' hw
  have h₄ : 0 ≤ localWeightBound p := by unfold localWeightBound; positivity
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ M * Real.exp 9 * ε)).trans
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ Real.exp 9 * localWeightBound p))

/-- Uniform local gradient constant for the j-th power of the barrier. -/
def barrierGradientConstant (p : ℝ) (j : ℕ) : ℝ :=
  (Real.exp 9 * localWeightBound p) ^ j * (j * barrierSlopeBound p)

/-- Uniform local Hessian constant for the j-th power of the barrier. -/
def barrierHessianConstant (p : ℝ) (j : ℕ) : ℝ :=
  (Real.exp 9 * localWeightBound p) ^ j *
    ((j * barrierSlopeBound p) ^ 2 + j * barrierMixedBound p)

/-- The first velocity derivative bound used in `eq:principal` and §6. -/
theorem barrier_gradient (hp : 0 ≤ p) (hη₀ : 0 ≤ η) (hη : η < 1)
    (hM : 0 < M) (hε : 0 < ε) (hK : 0 ≤ K) (hsmall : K * ε ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 2) (hw : ‖w - v‖ ≤ L x v / 16) (j : ℕ) :
    ‖iteratedFDeriv ℝ 1 (fun z => barrier p η M K ε t x z ^ j) w‖ ≤
      barrierGradientConstant p j * barrier p η M K ε t x v ^ j / L x v := by
  have hB := barrier_pos hM hε p η K t x v
  have hB' := barrier_pos hM hε p η K t x w
  have hL := L_pos x v
  have h₁ : 0 ≤ barrierSlopeBound p := by unfold barrierSlopeBound; positivity
  have h₂ : 0 ≤ localWeightBound p := by unfold localWeightBound; positivity
  have ht' : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hκ : |K * ε| ≤ 1 := by rwa [abs_of_nonneg (mul_nonneg hK hε.le)]
  have h := pow_le_pow_left₀ hB'.le (barrier_small_jump hp hη hM.le hε.le hK hsmall ht hw) j
  rw [norm_iteratedFDeriv_one]
  unfold barrierGradientConstant
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  rw [fderiv_barrier_pow, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hB' j), abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul h
    (mul_le_mul_of_nonneg_left (abs_barrierSlope hη₀ hη hκ ht' hw p a) (Nat.cast_nonneg _))
    (by positivity) (by positivity)).trans_eq (by rw [mul_pow]; ring)

/-- The second velocity derivative bound on the same ball. Taking j = 2
is the small-jump estimate for the squared barrier in `eq:principal`. -/
theorem barrier_hessian (hp : 0 ≤ p) (hη₀ : 0 ≤ η) (hη : η < 1)
    (hM : 0 < M) (hε : 0 < ε) (hK : 0 ≤ K) (hsmall : K * ε ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 2) (hw : ‖w - v‖ ≤ L x v / 16) (j : ℕ) :
    ‖iteratedFDeriv ℝ 2 (fun z => barrier p η M K ε t x z ^ j) w‖ ≤
      barrierHessianConstant p j * barrier p η M K ε t x v ^ j / L x v ^ 2 := by
  have hB := barrier_pos hM hε p η K t x v
  have hB' := barrier_pos hM hε p η K t x w
  have hL := L_pos x v
  have h₁ : 0 ≤ barrierSlopeBound p := by unfold barrierSlopeBound; positivity
  have h₂ : 0 ≤ localWeightBound p := by unfold localWeightBound; positivity
  have h₃ : 0 ≤ barrierMixedBound p := by unfold barrierMixedBound; positivity
  have ht' : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hκ : |K * ε| ≤ 1 := by rwa [abs_of_nonneg (mul_nonneg hK hε.le)]
  have h := pow_le_pow_left₀ hB'.le (barrier_small_jump hp hη hM.le hε.le hK hsmall ht hw) j
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  unfold barrierHessianConstant
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  rw [fderiv_fderiv_barrier_pow, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hB' j)]
  apply (mul_le_mul h (abs_add_le _ _) (abs_nonneg _) (by positivity)).trans
  simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  have h₄ := mul_le_mul_of_nonneg_left (abs_barrierSlope hη₀ hη hκ ht' hw p b)
    (Nat.cast_nonneg (α := ℝ) j)
  have h₅ := mul_le_mul_of_nonneg_left (abs_barrierSlope hη₀ hη hκ ht' hw p a)
    (Nat.cast_nonneg (α := ℝ) j)
  have h₆ := mul_le_mul_of_nonneg_left (abs_barrierMixed hη₀ hη hκ ht' hw p a b)
    (Nat.cast_nonneg (α := ℝ) j)
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul h₄ h₅ (by positivity) (by positivity)) h₆)
    (pow_nonneg (by positivity : 0 ≤ Real.exp 9 * localWeightBound p * barrier p η M K ε t x v)
      j)).trans_eq ?_
  rw [mul_pow]
  ring

end Boltzmann
