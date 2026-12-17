module

public import BoltzmannSoft.Data.Chain

/-!
# Derivatives of the radial weights

Section 2.4, immediately before the product estimate (`eq:product`, (2.8)).
The radial factors in (1.2), `eq:datum`, have order-j velocity derivatives
bounded by the original factor times Cⱼ V⁻ʲ. We prove this for every
bounded family of exponents of V with a fixed logarithmic exponent, using
the functions V/(e+V), 1/L(V) and the components of v/V. They are all
bounded and generate an algebra preserved by V times a directional
derivative. The resulting operator norm estimates
`profile_velocity_derivative` and `width_velocity_derivative` are uniform
in the soft exponent.
-/

@[expose] public section
noncomputable section

open scoped ContDiff RealInnerProductSpace

namespace BoltzmannSoft

namespace WeightDerivative

/-- The argument of the profile logarithm. -/
private def arg (v : Vel) := Real.exp 1 + bracket v

/-- The scaled logarithmic derivative of the argument. -/
private def ratio (v : Vel) := bracket v * (arg v)⁻¹

/-- The logarithm of the radial argument. -/
private def logV (v : Vel) := Real.log (arg v)

/-- A linear component divided by the velocity bracket. -/
private def proj (u v : Vel) := ⟪v,u⟫ * (bracket v)⁻¹

/-- Product of the algebraic and logarithmic powers. -/
private def weight (p q : ℝ) (v : Vel) := bracket v ^ p * logV v ^ q

private theorem arg_pos (v : Vel) : 0 < arg v := add_pos (Real.exp_pos _) (bracket_pos v)

private theorem logV_pos (v : Vel) : 0 < logV v := profile_log_pos v

private theorem weight_pos (p q : ℝ) (v : Vel) : 0 < weight p q v :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos v) _) (Real.rpow_pos_of_pos (logV_pos v) _)

/-- Ordinary derivative of a scalar field along a fixed direction. -/
private def Slope (h : Vel) (f g : Vel → ℝ) : Prop :=
  ∀ v : Vel, HasDerivAt (fun t : ℝ => f (v + t • h)) (g v) 0

variable {h : Vel} {f g A B : Vel → ℝ}

private theorem Slope.add (hf : Slope h f A) (hg : Slope h g B) :
    Slope h (fun v => f v + g v) (fun v => A v + B v) := fun v => (hf v).add (hg v)

private theorem Slope.mul (hf : Slope h f A) (hg : Slope h g B) :
    Slope h (fun v => f v * g v) (fun v => A v * g v + f v * B v) := by
  intro v
  have ht := (hf v).mul (hg v)
  simp only [zero_smul, add_zero] at ht
  exact ht

private theorem Slope.inv (hf : Slope h f A) (hp : ∀ v, 0 < f v) :
    Slope h (fun v => (f v)⁻¹) (fun v => -A v * (f v)⁻¹ ^ 2) := by
  intro v
  have ht := (hf v).inv (hp _).ne'
  simp only [zero_smul, add_zero, div_eq_mul_inv, inv_pow] at ht ⊢
  exact ht

private theorem Slope.rpow (hf : Slope h f A) (hp : ∀ v, 0 < f v) (p : ℝ) :
    Slope h (fun v => f v ^ p) (fun v => f v ^ p * (A v * p * (f v)⁻¹)) := by
  intro v
  have ht := (hf v).rpow_const (p := p) (.inl (hp _).ne')
  simp only [zero_smul, add_zero, Real.rpow_sub_one (hp v).ne', div_eq_mul_inv] at ht
  convert ht using 1
  ring

private theorem Slope.change (hf : Slope h f A) (he : ∀ v, A v = B v) :
    Slope h f B := fun v => (he v) ▸ hf v

private theorem slope_line (v h : Vel) : HasDerivAt (fun t : ℝ => v + t • h) h 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add v

private theorem slope_inner (h u : Vel) : Slope h (fun v => ⟪v,u⟫) (fun _ => ⟪h,u⟫) := by
  intro v
  simpa only [inner_zero_right, zero_add] using
    (slope_line v h).inner ℝ (hasDerivAt_const (0 : ℝ) u)

private theorem slope_bracket (h : Vel) : Slope h bracket (proj h) := by
  intro v
  have ht := ((slope_line v h).norm_sq.const_add (1 : ℝ)).sqrt (by positivity)
  simp only [zero_smul, add_zero] at ht
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), div_eq_mul_inv] at ht
  exact ht

private theorem slope_arg (h : Vel) : Slope h arg (proj h) := fun v =>
  (slope_bracket h v).const_add (Real.exp 1)

private theorem slope_logV (h : Vel) : Slope h logV (fun v => proj h v * (arg v)⁻¹) := by
  intro v
  have ht := (slope_arg h v).log (arg_pos _).ne'
  simp only [zero_smul, add_zero, div_eq_mul_inv] at ht
  exact ht

/-- The algebra of bounded coefficients under scaled differentiation. -/
private inductive Coeff : (Kernel → Vel → ℝ) → Prop
  | bounded {p : Kernel → ℝ} (hp : ∃ C : ℝ, ∀ k, |p k| ≤ C) : Coeff (fun k _ => p k)
  | ratio : Coeff (fun _ => ratio)
  | proj (u : Vel) : Coeff (fun _ => proj u)
  | invL : Coeff (fun _ v => (logV v)⁻¹)
  | add {a b} : Coeff a → Coeff b → Coeff (fun k v => a k v + b k v)
  | mul {a b} : Coeff a → Coeff b → Coeff (fun k v => a k v * b k v)

private theorem Coeff.const (r : ℝ) : Coeff (fun _ _ => r) := .bounded ⟨|r|, fun _ => le_rfl⟩

private theorem Coeff.bound {a : Kernel → Vel → ℝ} (ha : Coeff a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k v, |a k v| ≤ C := by
  induction ha with
  | bounded hp =>
    obtain ⟨C,hC⟩ := hp
    exact ⟨max C 0,le_max_right _ _,fun k _ => (hC k).trans (le_max_left _ _)⟩
  | ratio =>
    refine ⟨1,zero_le_one,fun _ v => ?_⟩
    have ha := arg_pos v
    have hv := bracket_pos v
    change |WeightDerivative.ratio v| ≤ 1
    unfold WeightDerivative.ratio
    rw [abs_of_pos (by positivity), ← div_eq_mul_inv, div_le_one ha]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  | proj u =>
    refine ⟨‖u‖, norm_nonneg _,fun _ v => ?_⟩
    change |WeightDerivative.proj u v| ≤ ‖u‖
    unfold WeightDerivative.proj
    rw [abs_mul, abs_of_pos (inv_pos.mpr (bracket_pos v)), ← div_eq_mul_inv,
      div_le_iff₀ (bracket_pos v), mul_comm ‖u‖]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_bracket v) (norm_nonneg _))
  | invL =>
    refine ⟨1,zero_le_one,fun _ v => ?_⟩
    rw [abs_of_pos (inv_pos.mpr (logV_pos v))]
    exact inv_le_one_of_one_le₀ (one_le_profile_log v)
  | add _ _ ia ib =>
    obtain ⟨C,hC,ha⟩ := ia
    obtain ⟨D,hD,hb⟩ := ib
    exact ⟨C+D, add_nonneg hC hD,fun k v => (abs_add_le _ _).trans (add_le_add (ha k v) (hb k v))⟩
  | mul _ _ ia ib =>
    obtain ⟨C,hC,ha⟩ := ia
    obtain ⟨D,hD,hb⟩ := ib
    exact ⟨C*D,mul_nonneg hC hD,fun k v => by
      rw [abs_mul]
      exact mul_le_mul (ha k v) (hb k v) (abs_nonneg _) hC⟩

private theorem Coeff.derivative {a : Kernel → Vel → ℝ} (ha : Coeff a) (h : Vel) :
    ∃ b, Coeff b ∧ ∀ k, Slope h (a k) (fun v => b k v * (bracket v)⁻¹) := by
  induction ha with
  | bounded hp =>
    refine ⟨_,.const 0,fun _ _ => ?_⟩
    simp only [zero_mul]
    exact hasDerivAt_const (0 : ℝ) _
  | ratio =>
    refine ⟨_,.add (.mul (.proj h) .ratio) (.mul (.const (-1)) (.mul (.proj h) (.mul .ratio .ratio))),
      fun _ => ((slope_bracket h).mul ((slope_arg h).inv arg_pos)).change ?_⟩
    intro v
    have := bracket_pos v
    unfold WeightDerivative.ratio
    field_simp
  | proj u =>
    refine ⟨_,.add (.const ⟪h,u⟫) (.mul (.const (-1)) (.mul (.proj u) (.proj h))),
      fun _ => ((slope_inner h u).mul ((slope_bracket h).inv bracket_pos)).change ?_⟩
    intro v
    unfold WeightDerivative.proj
    ring
  | invL =>
    refine ⟨_,.mul (.const (-1)) (.mul (.mul (.proj h) .ratio) (.mul .invL .invL)),
      fun _ => ((slope_logV h).inv logV_pos).change ?_⟩
    intro v
    have := bracket_pos v
    unfold WeightDerivative.ratio
    field_simp
  | add _ _ ia ib =>
    obtain ⟨_,hA,ha⟩ := ia
    obtain ⟨_,hB,hb⟩ := ib
    exact ⟨_,.add hA hB,fun k => ((ha k).add (hb k)).change fun _ => (add_mul ..).symm⟩
  | mul ha hb ia ib =>
    obtain ⟨_,hA,da⟩ := ia
    obtain ⟨_,hB,db⟩ := ib
    exact ⟨_,.add (.mul hA hb) (.mul ha hB),
      fun k => ((da k).mul (db k)).change fun _ => by ring⟩

private theorem slope_weight {p : Kernel → ℝ} (hp : ∃ C : ℝ, ∀ k, |p k| ≤ C)
    (q : ℝ) (h : Vel) :
    ∃ b, Coeff b ∧ ∀ k, Slope h (weight (p k) q) (fun v => weight (p k - 1) q v * b k v) := by
  refine ⟨_,.mul (.proj h) (.add (.bounded hp) (.mul (.const q) (.mul .ratio .invL))),
    fun k => (((slope_bracket h).rpow bracket_pos (p k)).mul
      ((slope_logV h).rpow logV_pos q)).change ?_⟩
  intro v
  have hV := bracket_pos v
  unfold weight ratio
  rw [Real.rpow_sub_one hV.ne']
  field_simp

private theorem evaluation {p : Kernel → ℝ} (hp : ∃ C : ℝ, ∀ k, |p k| ≤ C)
    (q : ℝ) {j : ℕ} (u : Fin j → Vel) :
    ∃ a, Coeff a ∧ ∀ k, (fun v => iteratedFDeriv ℝ j (weight (p k) q) v u) =
      (fun v => weight (p k - j) q v * a k v) := by
  induction j with
  | zero =>
    refine ⟨_,.const 1,fun k => ?_⟩
    simp only [Nat.cast_zero, sub_zero, mul_one]
    rfl
  | succ j ih =>
    have hp' : ∃ C : ℝ, ∀ k, |p k - (j:ℝ)| ≤ C := by
      obtain ⟨C,hC⟩ := hp
      exact ⟨C+j,fun k => (abs_sub _ _).trans
        (add_le_add (hC k) (abs_of_nonneg (Nat.cast_nonneg _)).le)⟩
    obtain ⟨a,ha,he⟩ := ih (Fin.tail u)
    obtain ⟨b,hb,db⟩ := ha.derivative (u 0)
    obtain ⟨c,hc,dc⟩ := slope_weight (p := fun k => p k - j) hp' q (u 0)
    refine ⟨_,.add (.mul hc ha) hb,fun k => ?_⟩
    have hs : ContDiff ℝ ((j+1:ℕ) : ℕ∞ω) (weight (p k) q) :=
      (powers_contDiff _ _).of_le (by simp)
    funext v
    have hd := hs.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast Nat.lt_succ_self j) v
    rw [hd.iteratedFDeriv_succ_apply_left',
      ← (hd.continuousMultilinear_apply_const (Fin.tail u)).lineDeriv_eq_fderiv,
      he k]
    change deriv (fun t : ℝ => weight (p k - j) q (v + t • u 0) * a k (v + t • u 0)) 0 = _
    rw [((dc k).mul (db k) v).deriv, Nat.cast_add, Nat.cast_one, ← sub_sub]
    unfold weight
    simp only [Real.rpow_sub_one (bracket_pos v).ne', div_eq_mul_inv]
    ring

private theorem uniform_derivative {p : Kernel → ℝ} (hp : ∃ C : ℝ, ∀ k, |p k| ≤ C)
    (q : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k v,
      ‖iteratedFDeriv ℝ j (weight (p k) q) v‖ ≤ C * (weight (p k) q v / bracket v ^ j) := by
  let T := fun z : Kernel × Vel => (weight (p z.1 - j) q z.2)⁻¹ •
    iteratedFDeriv ℝ j (weight (p z.1) q) z.2
  have hb (u : Fin j → Vel) : ∃ C : ℝ, ∀ z, ‖T z u‖ ≤ C := by
    obtain ⟨a,ha,he⟩ := evaluation hp q u
    obtain ⟨C,_,hC⟩ := ha.bound
    refine ⟨C,fun ⟨k,v⟩ => ?_⟩
    have h := congrFun (he k) v
    change iteratedFDeriv ℝ j (weight (p k) q) v u = _ at h
    change ‖(weight (p k - j) q v)⁻¹ • iteratedFDeriv ℝ j (weight (p k) q) v u‖ ≤ C
    rw [h, smul_eq_mul, inv_mul_cancel_left₀ (weight_pos ..).ne', Real.norm_eq_abs]
    exact hC k v
  obtain ⟨C,hC⟩ := InitialChain.uniform_norm_family T hb
  refine ⟨|C|+1,by positivity,fun k v => ?_⟩
  have h := (hC (k,v)).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  change ‖(weight (p k - j) q v)⁻¹ • iteratedFDeriv ℝ j (weight (p k) q) v‖ ≤ _ at h
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos ..).le),
    inv_mul_le_iff₀ (weight_pos ..)] at h
  apply h.trans_eq
  unfold weight
  rw [Real.rpow_sub_natCast (bracket_pos v).ne']
  ring

end WeightDerivative

open WeightDerivative

/-- Order-j derivatives of the algebraic-logarithmic profile B(V)
cost j inverse powers of V as used before (2.8). -/
theorem profile_velocity_derivative (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k v, ‖iteratedFDeriv ℝ j (profile k) v‖ ≤
      C * (profile k v / bracket v ^ j) := by
  have hp : ∃ C : ℝ, ∀ k, |-degree k| ≤ C := by
    refine ⟨3,fun k => ?_⟩
    rw [abs_neg, abs_of_pos (degree_pos k)]
    unfold degree
    linarith only [k.neg]
  have he (k : Kernel) : profile k = weight (-degree k) (-(9/10)) := by
    funext v
    unfold profile weight logV arg
    rw [Real.rpow_neg (bracket_pos v).le, Real.rpow_neg (profile_log_pos v).le, ← mul_inv, one_div]
  simp_rw [he]
  exact uniform_derivative (p := fun k => -degree k) hp _ j

/-- Order-j derivatives of the concentration factor D(V) cost j
inverse powers of V with a constant independent of γ. -/
theorem width_velocity_derivative (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k v, ‖iteratedFDeriv ℝ j (width k) v‖ ≤
      C * (width k v / bracket v ^ j) :=
  uniform_derivative (p := widthExponent) ⟨5/3,fun k => by
    rw [abs_of_pos (widthExponent_pos k)]
    exact (width_range k).2⟩ (1/24) j

end BoltzmannSoft
