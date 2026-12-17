module

public import Landau.Singularity.SpatialEstimates
public import Landau.Singularity.Translation
public import Landau.Bernstein.Diffusion

/-!
# Lower order terms in the twice differentiated equation

Section 4.5. We show that contractions involving at most one spatial
derivative of the diffusion coefficient are negligible on the H₂*
scale. This is uniform in the spatial point at zero velocity. The
reaction term on the same scale also vanishes.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

/-- A word containing a single unscaled spatial derivative. -/
def dx (k : Fin 3) : Word 1 := ![(true, k)]

/-- Exactly one spatial letter occurs in this word. -/
@[simp] theorem count_dx (k : Fin 3) : wCount (dx k) = 1 := by simp [dx, cost]

/-- Product rule with both differentiations in the same spatial direction. -/
theorem xx_mul {F G : Phase → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (q : Phase) (k : Fin 3) :
    mixed (xx k k) 1 (fun p => F p * G p) q =
      mixed (xx k k) 1 F q * G q + F q * mixed (xx k k) 1 G q +
        2 * (mixed (dx k) 1 F q * mixed (dx k) 1 G q) := by
  simp only [mixed_xx, hessian_mul (hF.of_le (by simp)) (hG.of_le (by simp)),
    dx, mixed_single, directional, dir, ↓reduceIte, one_smul]
  ring

/-- The product of a single derivative of the matrix and one of Y²g
has strictly lower order than H₂*. -/
theorem tendsto_cross_rate :
    Tendsto (fun s => coeffRate 1 s * localGrowth 1 s 0 / Hstar 2 s) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := tendsto_Lambda_pow_mul_rpow_div_Hstar 0 (by norm_num : (1 / 2 : ℝ) < 1)
  have h₂ := tendsto_Lambda_pow_mul_rpow_div_Hstar 2 (by norm_num : (1 / 2 : ℝ) < 1)
  have h₃ := tendsto_Lambda_pow_div_Hstar 3
  have h₄ := tendsto_Lambda_pow_div_Hstar 5
  have h := ((h₁.const_mul (D 1)).add h₂).add ((h₃.const_mul (D 1)).add h₄)
  simp only [mul_zero, add_zero, pow_zero, one_mul] at h
  refine h.congr fun s => ?_
  norm_num [coeffRate, localGrowth]
  ring

/-- When neither derivative falls on the matrix, the interpolation
estimate leaves at most Λ⁵s⁻²ᐟ³. -/
theorem tendsto_lower_rate :
    Tendsto (fun s => coeffRate 0 s * interpolationRate s (2 / 3) / Hstar 2 s)
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_Lambda_pow_mul_rpow_div_Hstar 5 (by norm_num : (2 / 3 : ℝ) < 1)).congr ?_
  intro s
  rw [coeffRate, ite_eq_left rfl, interpolationRate, pow_succ' (Lambda s) 4, mul_assoc]

variable {α : Type*} {l : Filter α} {t : α → ℝ} {ε : ℝ} {C : ℕ → ℝ}
variable {g : ℝ → Phase → ℝ}

/-- Separate bounds on two factors transfer the vanishing of the
normalized product of the rates to the normalized product itself. -/
theorem tendsto_lower_product {F G : α → ℝ} {R S : ℝ → ℝ} {A B : ℝ}
    (ht : Tendsto t l (𝓝[<] 1))
    (h : Tendsto (fun s => R s * S s / Hstar 2 s) (𝓝[>] 0) (𝓝 0))
    (hF : ∀ᶠ a in l, |F a| ≤ A * R (1 - t a))
    (hG : ∀ᶠ a in l, |G a| ≤ B * S (1 - t a)) :
    Tendsto (fun a => F a * G a / Hstar 2 (1 - t a)) l (𝓝 0) := by
  have h₁ := (h.comp (tendsto_remaining_time.comp ht)).const_mul (A * B)
  rw [mul_zero] at h₁
  refine tendsto_zero_of_abs_le h₁ ?_
  filter_upwards [hF, hG] with a ha hb
  have hp := Hstar_pos 2 (1 - t a)
  rw [abs_div, abs_of_pos hp, abs_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul ha hb (abs_nonneg _)
    ((abs_nonneg _).trans ha)) hp.le).trans_eq ?_
  simp only [Function.comp_apply]
  ring

/-- The velocity zero slice eventually lies in the regime sD ≤ 1. -/
theorem eventually_zero_local (ht : Tendsto t l (𝓝[<] 1)) :
    ∀ᶠ a in l, (1 - t a) * D (bracket 0) ≤ 1 := by
  have h := ((tendsto_remaining_time.comp ht).mono_right nhdsWithin_le_nhds).mul_const
    (D (bracket 0))
  rw [zero_mul] at h
  exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h' => le_of_lt h'

/-- Mixed product with exactly one derivative on each factor. -/
theorem tendsto_cross_product (hg : Controlled ε C g) (ht : Tendsto t l (𝓝[<] 1))
    (x : α → Vel) (i j k : Fin 3) :
    Tendsto (fun a => Aword (1 - t a) (g (t a)) (dx k) i j (x a, 0) *
      mixed (dx k) 1 (Y2 (1 - t a) (g (t a)) i j) (x a, 0) / Hstar 2 (1 - t a))
      l (𝓝 0) := by
  refine tendsto_lower_product (R := coeffRate 1) (S := fun s => localGrowth 1 s 0)
    (A := coeffConst C 1) (B := localYConst C 1) ht tendsto_cross_rate ?_ ?_
  · filter_upwards [ht.eventually eventually_preFocus] with a ha
    simpa only [count_dx, Aword] using
      unscaled_A hg (dx k) (by simp) ha (x a, 0) i j
  · filter_upwards [ht.eventually eventually_preFocus, eventually_zero_local ht] with a ha hl
    have h := hg.local_Y (dx k) ha (x a, 0) hl i j
    rw [count_dx] at h
    have hp : P (x a) 0 ≤ 1 := (P_le_B _ _).trans (B_le_one (one_le_bracket _))
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (localYConst_nonneg hg 1)
      hp) (localGrowth_pos _ (sub_pos.mpr ha.2) _).le)

/-- Product with both derivatives on Y²g and none on the matrix. -/
theorem tendsto_lower_entry (hg : Controlled ε C g) (ht : Tendsto t l (𝓝[<] 1))
    (x : α → Vel) (i j k : Fin 3) :
    Tendsto (fun a => diffusion (1 - t a) (g (t a)) (x a, 0) i j *
      mixed (xx k k) 1 (Y2 (1 - t a) (g (t a)) i j) (x a, 0) / Hstar 2 (1 - t a))
      l (𝓝 0) := by
  obtain ⟨A, _, ha⟩ := spatial_Y2 hg (xx k k) (by simp) i j
  refine tendsto_lower_product (R := coeffRate 0) (S := fun s => interpolationRate s (2 / 3))
    (A := coeffConst C 0) (B := A) ht tendsto_lower_rate ?_ ?_
  · filter_upwards [ht.eventually eventually_preFocus] with a ht'
    simpa only [mixed_zero, wCount_empty] using
      unscaled_A hg (n := 0) Fin.elim0 (by simp) ht' (x a, 0) i j
  · filter_upwards [ht.eventually eventually_preFocus] with a ht'
    exact ha _ ht' _

/-- The first two derivatives of the reaction term cost at most Λ⁴ on
the zero velocity slice. -/
theorem reaction_xx_le (hg : Controlled ε C g) (k : Fin 3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Vel,
      |mixed (xx k k) 1 (fun p => g t p * g t p) (x, 0)| ≤ A * Lambda (1 - t) ^ 4 := by
  obtain ⟨A, hA, ha⟩ := spatial_fine hg (xx k k) (by simp)
  have hc := mixedConst_pos hg 0
  refine ⟨2 * A * mixedConst C 0 + 2 * (mixedConst C 1) ^ 2, by positivity,
    fun t ht x => ?_⟩
  have hb {n : ℕ} (I : Word n) (hI : wCount I ≤ 1) :
      |mixed I 1 (g t) (x, 0)| ≤ mixedConst C n :=
    (hg.mixed_bound I hI ht (x, 0)).trans
      (mul_le_of_le_one_right (mixedConst_pos hg _).le (P_mul_D_le_one _ _))
  have h₀ : |g t (x, 0)| ≤ mixedConst C 0 := hb (n := 0) Fin.elim0 (by simp)
  have h₁ := hb (dx k) (by simp)
  have h₂ := ha _ ht x
  rw [interpolationRate, neg_zero, rpow_zero, mul_one] at h₂
  have h₃ := mul_le_mul h₂ h₀ (abs_nonneg _) ((abs_nonneg _).trans h₂)
  have h₄ := (pow_le_pow_left₀ (abs_nonneg _) h₁ 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_lambda_time ht) (n := 4)))
  rw [xx_mul (hg.smooth _ ht) (hg.smooth _ ht)]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith only [h₃, h₄]

/-- Negligibility of the second derivative of g². -/
theorem tendsto_reaction_xx (hg : Controlled ε C g) (ht : Tendsto t l (𝓝[<] 1))
    (x : α → Vel) (k : Fin 3) :
    Tendsto (fun a => mixed (xx k k) 1 (fun p => g (t a) p * g (t a) p) (x a, 0) /
      Hstar 2 (1 - t a)) l (𝓝 0) := by
  obtain ⟨A, _, ha⟩ := reaction_xx_le hg k
  have h := ((tendsto_Lambda_pow_div_Hstar 4).comp (tendsto_remaining_time.comp ht)).const_mul A
  rw [mul_zero] at h
  refine tendsto_zero_of_abs_le h ?_
  filter_upwards [ht.eventually eventually_preFocus] with a ht'
  have hp := Hstar_pos 2 (1 - t a)
  rw [abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (ha _ ht' (x a)) hp.le).trans_eq (mul_div_assoc _ _ _)

end Landau.Singularity
