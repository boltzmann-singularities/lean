module

public import Landau.Singularity.Interpolation

/-!
# Intermediate derivatives at v = 0

The estimates `eq:crude` and `eq:fine` supply the starting exponents.
By repeated one-dimensional interpolation we get third and fourth
spatial derivative bounds with powers 4/3 and 8/3, respectively.
Consequently the factors s and s² coming from the Y directions leave
at worst s⁻²ᐟ³, as required in §4.5.
-/

@[expose] public section
noncomputable section

open Real Set
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}

/-- All local bounds at zero velocity cost at most Λ⁴ s⁻ᵏ for k+1
spatial derivatives. -/
theorem localGrowth_zero_le (k : ℕ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    localGrowth (k + 1) s 0 ≤ (D 1 ^ (k + 1) + 1) * interpolationRate s k := by
  have hl := Kernel.one_le_Lambda hs
  have hd := D_pos zero_lt_one
  have h₁ : 1 ≤ s ^ (-(k : ℝ)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2 (by simp)
  have h₂ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl (n := 4)) h₁
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 4))
    (zero_le_one.trans h₁)
  have h₄ := le_mul_of_one_le_right (pow_nonneg hd.le (k + 1)) h₂
  rw [localGrowth, ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one, bracket_zero,
    ← rpow_natCast s k, ← rpow_neg hs.1.le, interpolationRate]
  linarith only [h₃, h₄]

/-- Starting exponents for all positive orders from `eq:crude`. -/
theorem spatial_crude (hg : Controlled ε C g) (k : ℕ) :
    SpatialEstimate g (k + 1) k := by
  intro n I hI
  have hd := D_pos zero_lt_one
  have hc := localGConst_nonneg hg n
  refine ⟨localGConst C n * (D 1 ^ (k + 1) + 1), by positivity, fun t ht y => ?_⟩
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hp : P y 0 ≤ 1 := (P_le_B _ _).trans (B_le_one (one_le_bracket _))
  have h := hg.local_g I ht (y, 0)
  rw [hI] at h
  refine h.trans ((mul_le_mul (mul_le_of_le_one_right hc hp)
    (localGrowth_zero_le k hs) (localGrowth_pos _ hs.1 _).le hc).trans_eq ?_)
  ring

/-- At spatial order two the improved estimate gives a purely
logarithmic bound uniformly in y. -/
theorem spatial_fine (hg : Controlled ε C g) : SpatialEstimate g 2 0 := by
  intro n I hI
  let A := fineConst C n * ε
  let B := 2 ^ n * datumNormConst n
  have hA : 0 ≤ A := mul_nonneg (fineConst_nonneg hg n) hg.pos.le
  have hB : 0 ≤ B := mul_nonneg (by positivity) (datumNormConst_nonneg n)
  have hd := D_pos zero_lt_one
  have hb : 0 ≤ fineSpatialCost 1 := by unfold fineSpatialCost; positivity
  refine ⟨A * (fineSpatialCost 1 + 1) + B * D 1 ^ 2, by positivity, fun t ht y => ?_⟩
  have hL := one_le_pow₀ (one_le_lambda_time ht) (n := 4)
  have hp : P y 0 ≤ 1 := (P_le_B _ _).trans (B_le_one (one_le_bracket _))
  have hw : fineWeight (1 - t) 0 ≤ (fineSpatialCost 1 + 1) * Lambda (1 - t) ^ 4 := by
    rw [fineWeight, bracket_zero]
    linarith only [le_mul_of_one_le_right hb hL]
  have hg' := (fine hg I hI ht (y, 0)).trans (mul_le_mul (mul_le_of_le_one_right hA hp)
    hw (fineWeight_nonneg _ _) hA)
  have hi := initial_mixed_bound I (y, 0)
  simp only [hI, bracket_zero] at hi
  have hi' := (hi.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hp)
    (sq_nonneg _))).trans (le_mul_of_one_le_right (mul_nonneg hB (sq_nonneg _)) hL)
  have h := abs_sub_le (mixed I 1 (g t) (y, 0)) (mixed I 1 initial (y, 0)) 0
  rw [sub_zero, sub_zero] at h
  refine h.trans ((add_le_add hg' hi').trans_eq ?_)
  rw [interpolationRate, neg_zero, rpow_zero]
  ring

/-- Fourth spatial derivatives. The intermediate estimates here have
exponents slightly better than the requested ones. -/
theorem spatial_four (hg : Controlled ε C g) : SpatialEstimate g 4 (8 / 3) := by
  have h₂ := spatial_fine hg
  have h₃ := h₂.interpolate (spatial_crude hg 3) hg
  have h₄ := h₃.interpolate (spatial_crude hg 4) hg
  have h₅ := h₄.interpolate (spatial_crude hg 5) hg
  have h₃' := h₂.interpolate h₄ hg
  exact (h₃'.interpolate h₅ hg).mono (by norm_num)

/-- Third spatial derivatives. -/
theorem spatial_three (hg : Controlled ε C g) : SpatialEstimate g 3 (4 / 3) :=
  ((spatial_fine hg).interpolate (spatial_four hg) hg).mono (by norm_num)

/-- The bound at order 2 + k, for k = 0,1,2, with the compensating
factor of sᵏ on the left. -/
theorem spatial_scaled (hg : Controlled ε C g) (I : Word n) {k : ℕ} (hk : k ≤ 2)
    (hI : wCount I = 2 + k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ y : Vel,
      |(1 - t) ^ k * mixed I 1 (g t) (y, 0)| ≤ A * interpolationRate (1 - t) (k / 3) := by
  have h : SpatialEstimate g (2 + k) (4 * k / 3) := by
    interval_cases k
    · simpa using spatial_fine hg
    · simpa using spatial_three hg
    · exact (spatial_four hg).mono (by norm_num)
  obtain ⟨A, hA, ha⟩ := h I hI
  refine ⟨A, hA, fun t ht y => ?_⟩
  have hs := sub_pos.mpr ht.2
  have he : (1 - t) ^ k * (1 - t) ^ (-(4 * k / 3 : ℝ)) = (1 - t) ^ (-(k / 3 : ℝ)) := by
    rw [← rpow_natCast, ← rpow_add hs]
    congr 1
    ring
  rw [abs_mul, abs_of_pos (pow_pos hs _)]
  refine (mul_le_mul_of_nonneg_left (ha _ ht y) (pow_pos hs _).le).trans_eq ?_
  rw [interpolationRate, interpolationRate, ← he]
  ring

/-- Reordering two additional unscaled letters as leading letters. -/
theorem mixed_pair_after (I : Word n) (d e : Direction) {F : Phase → ℝ}
    (hf : ContDiff ℝ ∞ F) (q : Phase) :
    mixed (pairWord d e) 1 (mixed I 1 F) q = mixed (prepend d (prepend e I)) 1 F q := by
  rw [mixed_pair, mixed_cons _ _ _ hf, mixed_cons _ _ _ hf,
    directional_twice _ _ (mixed_smooth _ _ hf)]

/-- One summand from the Y expansion, with its exact number of
additional spatial letters before weakening to exponent 2/3. -/
theorem spatial_scaled_pair (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    (d e : Direction) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ y : Vel,
      |(1 - t) ^ (cost d + cost e) * mixed (pairWord d e) 1 (mixed I 1 (g t)) (y, 0)| ≤
        A * interpolationRate (1 - t) (2 / 3) := by
  have hk : cost d + cost e ≤ 2 := Nat.add_le_add (cost_le_one d) (cost_le_one e)
  obtain ⟨A, hA, ha⟩ := spatial_scaled hg (prepend d (prepend e I)) hk
    (by rw [wCount_prepend, wCount_prepend, hI]; omega)
  refine ⟨A, hA, fun t ht y => ?_⟩
  rw [mixed_pair_after _ _ _ (hg.smooth _ ht)]
  refine (ha t ht y).trans (mul_le_mul_of_nonneg_left ?_ hA)
  have hle : ((cost d + cost e : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge
    (sub_pos.mpr ht.2) (sub_le_self _ ht.1) (by linarith)) (by positivity)

/-- Uniform estimate for ∇²Y²g, after differentiation in any additional
Z directions. This is the interpolation estimate used in §4.5. -/
theorem spatial_Y2 (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    (i j : Fin 3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ y : Vel,
      |mixed I 1 (Y2 (1 - t) (g t) i j) (y, 0)| ≤ A * interpolationRate (1 - t) (2 / 3) := by
  obtain ⟨A, hA, ha⟩ := spatial_scaled_pair hg I hI (false, i) (false, j)
  obtain ⟨B, hB, hb⟩ := spatial_scaled_pair hg I hI (true, i) (false, j)
  obtain ⟨C', hC', hc⟩ := spatial_scaled_pair hg I hI (false, i) (true, j)
  obtain ⟨D', hD', hd⟩ := spatial_scaled_pair hg I hI (true, i) (true, j)
  refine ⟨A + B + C' + D', by positivity, fun t ht y => ?_⟩
  have h := add_le_add (add_le_add (add_le_add (ha t ht y) (hb t ht y)) (hc t ht y))
    (hd t ht y)
  simp only [cost, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, pow_zero, one_mul,
    pow_one, show (1 : ℕ) + 1 = 2 by decide] at h
  rw [mixed_Y2 _ _ (hg.smooth _ ht), Y2_expand]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans (h.trans_eq ?_)
  ring

end Landau.Singularity
