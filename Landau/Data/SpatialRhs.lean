module

public import Landau.Data.SpatialRates
public import Landau.Singularity.FineRhs

/-!
# Improved estimate with a single spatial derivative

Section 4.4, the improved bound after (4.3) (`eq:Hj`). The proof splits
at sD = 1. In the inner region we differentiate the products in the
equation, inserting `unscaled_A` and `Controlled.local_Y`. Outside it
the scaled (3.2) (`eq:rhs`) already suffices. `Controlled.one_spatial_rhs`
allows any number of additional pure Z factors. `Controlled.spatial_rhs`
is the estimate in any spatial direction of norm at most one.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Landau
open Singularity Bernstein

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}

/-- The two regions need different constants but the same growth factor. -/
def spatialWordConst (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (4 * C n) ((9 + 8 * π) * 2 ^ n * wordCost C n ^ 2 * 218)

/-- The spatial word constant dominates the generic estimate. -/
theorem le_spatialWordConst (hg : Controlled ε C g) (n : ℕ) :
    C n ≤ spatialWordConst C n :=
  (show C n ≤ 4 * C n by linarith only [hg.const_pos n]).trans (le_max_left _ _)

/-- Positivity of the improved estimate's coefficient. -/
theorem spatialWordConst_pos (hg : Controlled ε C g) (n : ℕ) :
    0 < spatialWordConst C n := (hg.const_pos n).trans_le (le_spatialWordConst hg n)

private def spatialProduct (C : ℕ → ℝ) (n : ℕ) (s : ℝ) (q : Phase) : ℝ :=
  2 ^ n * (wordCost C n ^ 2 * P q.1 q.2 * (218 * (D (bracket q.2) * s ^ (-(1/2:ℝ)))))

private theorem spatial_entry (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (hq : (1 - t) * D (bracket q.2) ≤ 1)
    (i j : Fin 3) :
    |mixed I 1 (fun p => diffusion (1 - t) (g t) p i j *
        Y2 (1 - t) (g t) i j p) q| ≤ spatialProduct C n (1 - t) q := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hr := rpow_pos_of_pos hs.1 (-(1/2:ℝ))
  have hd := D_pos (bracket_pos q.2)
  refine abs_mixed_mul_le I 1 (.of_forall fun _ => (smooth_A hg ht i j).contDiffAt)
    (.of_forall fun _ => (smooth_Y2 (hg.smooth _ ht) _ i j).contDiffAt) ?_
  intro l r J K h h'
  rw [hI] at h'
  exact product_le (unscaled_A hg J (by omega) ht q i j) (hg.local_Y K ht q hq i j)
    (coeffConst_nonneg hg l) (localYConst_nonneg hg r) (P_pos _ _).le
    (le_wordCost hg (show l ≤ n by omega)).1 (le_wordCost hg (show r ≤ n by omega)).2.2
    (by positivity) (spatial_coeff_product hs q.2 h')

private theorem spatial_reaction (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (fun p => g t p * g t p) q| ≤ spatialProduct C n (1 - t) q := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hr := rpow_pos_of_pos hs.1 (-(1/2:ℝ))
  have hd := D_pos (bracket_pos q.2)
  have hm : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ (g t) p :=
    .of_forall fun _ => (hg.smooth _ ht).contDiffAt
  refine abs_mixed_mul_le I 1 hm hm ?_
  intro l r J K h h'
  rw [hI] at h'
  have hp : P q.1 q.2 ≤ 1 := (P_le_B _ _).trans (B_le_one (one_le_bracket _))
  have hJ := (hg.local_g J ht q).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (localGConst_nonneg hg l) hp)
      (localGrowth_pos _ hs.1 _).le)
  exact product_le hJ (hg.local_g K ht q) (localGConst_nonneg hg l)
    (localGConst_nonneg hg r) (P_pos _ _).le (le_wordCost hg (show l ≤ n by omega)).2.1
    (le_wordCost hg (show r ≤ n by omega)).2.1 (by positivity)
    (spatial_reaction_product hs q.2 h')

/-- The near and far estimates for one spatial derivative, with arbitrary
additional velocity derivatives. -/
theorem Controlled.one_spatial_rhs (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (movingRhs ε (1 - t) (g t)) q| ≤
      spatialWordConst C n * ε * P q.1 q.2 * D (bracket q.2) * (1 - t) ^ (-(1/2:ℝ)) := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have ht' := hs.1
  have hp := P_pos q.1 q.2
  have hd := D_pos (bracket_pos q.2)
  have he := hg.pos
  have hc := hg.const_pos n
  have H {c : ℝ} (h : c ≤ spatialWordConst C n) :
      c * ε * P q.1 q.2 * D (bracket q.2) * (1 - t) ^ (-(1/2:ℝ)) ≤
        spatialWordConst C n * ε * P q.1 q.2 * D (bracket q.2) * (1 - t) ^ (-(1/2:ℝ)) := by
    gcongr
  rcases le_total ((1 - t) * D (bracket q.2)) 1 with hq | hq
  · rw [mixed_rhs hg I ht, abs_mul, abs_of_pos he]
    refine le_trans ?_ (H (le_max_right _ _))
    have h₁ := abs_sum_matrix (spatial_entry hg I hI ht q hq)
    have h₂ := mul_le_mul_of_nonneg_left (spatial_reaction hg I hI ht q)
      (show 0 ≤ 8 * π by positivity)
    calc
      _ ≤ ε * (9 * spatialProduct C n (1 - t) q + 8 * π * spatialProduct C n (1 - t) q) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) he.le
        rw [abs_mul, abs_of_pos (show 0 < 8 * π by positivity)]
        exact add_le_add h₁ h₂
      _ = _ := by unfold spatialProduct; ring
  · have hz : zeta q.1 q.2 ≤ D (bracket q.2) := div_le_self hd.le (one_le_bracket _)
    have hl : lam (1 - t) q.1 q.2 ≤ 2 * ((1 - t) * D (bracket q.2)) := by
      unfold lam
      linarith only [hq, mul_le_mul_of_nonneg_left hz ht'.le]
    have h := hg.rhs I t ht q
    rw [mixed_eq_pow I (1 - t), hI, pow_one, abs_mul, abs_of_pos ht'] at h
    have hc' := mul_pos (mul_pos hc he) (weight_pos 1 ht'.le q.1 q.2)
    refine le_trans ?_ (H (le_max_left _ _))
    refine le_of_mul_le_mul_left
      (h.trans ((mul_le_mul_of_nonneg_left (rate_le_half hs q.2) hc'.le).trans ?_)) ht'
    rw [weight, pow_one]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp.le) (by positivity))
      (by positivity)).trans_eq ?_
    ring

/-- The cost of passing from coordinate directions to any unit vector. -/
def spatialConst (C : ℕ → ℝ) : ℝ := 3 * spatialWordConst C 1

/-- Nonnegativity of the constant for arbitrary unit directions. -/
theorem spatialConst_nonneg (hg : Controlled ε C g) : 0 ≤ spatialConst C :=
  mul_nonneg (by norm_num) (spatialWordConst_pos hg _).le

/-- A unit spatial derivative is controlled by three coordinate derivatives. -/
theorem spatial_le_of_coordinate {A : ℝ} {T : Phase →L[ℝ] ℝ}
    (hT : ∀ i : Fin 3, |T (dir 1 (true,i))| ≤ A) (e : Vel) (he : ‖e‖ ≤ 1) :
    |T (e,0)| ≤ 3 * A := by
  have hex : ∑ i : Fin 3, e i • dir 1 (true,i) = (e,0) := by
    ext i <;> fin_cases i <;> simp [Fin.sum_univ_three, dir, PiLp.add_apply, PiLp.smul_apply]
  rw [← hex, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin 3) : |T (e i • dir 1 (true,i))| ≤ A := by
    rw [map_smul, smul_eq_mul, abs_mul, ← Real.norm_eq_abs (e i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((PiLp.norm_apply_le e i).trans he)).trans (hT i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The §4.4 spatial derivative estimate in an arbitrary direction, uniform
both in phase space and in time. -/
theorem Controlled.spatial_rhs (hg : Controlled ε C g) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    (q : Phase) (e : Vel) (he : ‖e‖ ≤ 1) :
    |fderiv ℝ (movingRhs ε (1-t) (g t)) q (e,0)| ≤
      spatialConst C * ε * P q.1 q.2 * D (bracket q.2) * (1-t)^(-(1/2:ℝ)) := by
  have h (i : Fin 3) := hg.one_spatial_rhs ![(true,i)] (by simp [cost]) ht q
  simp only [mixed_single, directional] at h
  exact (spatial_le_of_coordinate h e he).trans_eq (by unfold spatialConst; ring)

end Landau
