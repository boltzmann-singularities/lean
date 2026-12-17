module

public import Landau.Singularity.FineRates
public import Landau.Singularity.UnscaledA
public import Landau.Bernstein.Contraction

/-!
# Differentiating the right hand side twice in space

Section 4.4. The local bounds on g, on Y²g, and on the matrix entries
control all terms in the Leibniz expansion. The word may contain an
arbitrary number of additional velocity derivatives. In the region
sD ≤ 1 the bound is Λ D² + s⁻¹ Λ³ after dividing by εP.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}

/-- Component of the Y Hessian of a field. -/
def Y2 (s : ℝ) (F : Phase → ℝ) (i j : Fin 3) (q : Phase) : ℝ :=
  fderiv ℝ (fderiv ℝ F) q (yDir s i) (yDir s j)

/-- Components of the Y Hessian are smooth at fixed time. -/
theorem smooth_Y2 {F : Phase → ℝ} (hF : ContDiff ℝ ∞ F) (s : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (Y2 s F i j) := by
  unfold Y2
  rw [← funext (directional_twice _ _ hF)]
  exact directional_smooth _ (directional_smooth _ hF)

/-- Reduction of the full differentiated right hand side to scalar products. -/
theorem mixed_rhs (hg : Controlled ε C g) (I : Word n)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    mixed I 1 (movingRhs ε (1 - t) (g t)) q =
      ε * ((∑ i, ∑ j, mixed I 1 (fun p => diffusion (1 - t) (g t) p i j *
        Y2 (1 - t) (g t) i j p) q) + 8 * π * mixed I 1 (fun p => g t p * g t p) q) := by
  let F := fun i j (p : Phase) => diffusion (1 - t) (g t) p i j * Y2 (1 - t) (g t) i j p
  have hF (i j : Fin 3) : ContDiff ℝ ∞ (F i j) :=
    (smooth_A hg ht i j).mul (smooth_Y2 (hg.smooth t ht) _ i j)
  have hFi (i : Fin 3) : ContDiff ℝ ∞ (fun p => ∑ j, F i j p) :=
    ContDiff.sum fun j _ => hF i j
  have hFs : ContDiff ℝ ∞ (fun p => ∑ i, ∑ j, F i j p) :=
    ContDiff.sum fun i _ => hFi i
  have hG := (hg.smooth t ht).mul (hg.smooth t ht)
  have hR : ContDiff ℝ ∞ (fun p => 8 * π * (g t p * g t p)) := contDiff_const.mul hG
  change mixed I 1 (fun p => ε * ((∑ i, ∑ j, F i j p) + 8 * π * g t p ^ 2)) q = _
  simp only [sq]
  rw [mixed_const_mul I 1 ε (hFs.add hR), mixed_add I 1 hFs hR,
    mixed_const_mul I 1 _ hG,
    mixed_sum I 1 Finset.univ (fun i p => ∑ j, F i j p) (fun i _ => hFi i)]
  exact congrArg (fun z => ε * (z + 8 * π * mixed I 1 (fun p => g t p * g t p) q))
    (Finset.sum_congr rfl fun i _ => mixed_sum I 1 Finset.univ (F i) (fun j _ => hF i j) q)

/-- Sum of constants up to order n. This avoids any monotonicity
requirement on the sequence in (3.1). -/
def wordCost (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (coeffConst C k + localGConst C k + localYConst C k)

/-- Each coefficient needed for a product at order n is included. -/
theorem le_wordCost (hg : Controlled ε C g) {k : ℕ} (hk : k ≤ n) :
    coeffConst C k ≤ wordCost C n ∧ localGConst C k ≤ wordCost C n ∧
      localYConst C k ≤ wordCost C n := by
  have h (i : ℕ) : 0 ≤ coeffConst C i + localGConst C i + localYConst C i :=
    add_nonneg (add_nonneg (coeffConst_nonneg hg i) (localGConst_nonneg hg i))
      (localYConst_nonneg hg i)
  have hle : coeffConst C k + localGConst C k + localYConst C k ≤ wordCost C n :=
    Finset.single_le_sum (fun i _ => h i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact ⟨(le_add_of_nonneg_right (localGConst_nonneg hg k)).trans
    ((le_add_of_nonneg_right (localYConst_nonneg hg k)).trans hle),
    (le_add_of_nonneg_left (coeffConst_nonneg hg k)).trans
      ((le_add_of_nonneg_right (localYConst_nonneg hg k)).trans hle),
    (le_add_of_nonneg_left (add_nonneg (coeffConst_nonneg hg k)
      (localGConst_nonneg hg k))).trans hle⟩

/-- Combine separate upper bounds with a common product estimate on the rates. -/
theorem product_le {u v a b R S T p N : ℝ} (hu : |u| ≤ a * R)
    (hv : |v| ≤ b * p * S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (han : a ≤ N) (hbn : b ≤ N) (ht' : 0 ≤ T) (ht : R * S ≤ T) :
    |u * v| ≤ N ^ 2 * p * T := by
  rw [abs_mul]
  have h₁ := mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  have h₂ := mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg ha hb) hp)
  have h₃ := mul_le_mul han hbn hb (ha.trans han)
  refine h₁.trans ?_
  rw [show a * R * (b * p * S) = a * b * p * (R * S) by ring, sq]
  exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ hp) ht')

/-- Common bound for one scalar product in the differentiated equation. -/
def productCost (C : ℕ → ℝ) (n : ℕ) (s : ℝ) (q : Phase) : ℝ :=
  2 ^ n * (wordCost C n ^ 2 * P q.1 q.2 * (12 * fineRate s q.2))

/-- The part of the equation with the Y Hessian and one matrix entry. -/
theorem fine_entry (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (hq : (1 - t) * D (bracket q.2) ≤ 1)
    (i j : Fin 3) :
    |mixed I 1 (fun p => diffusion (1 - t) (g t) p i j *
        Y2 (1 - t) (g t) i j p) q| ≤ productCost C n (1 - t) q := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  refine abs_mixed_mul_le I 1 (.of_forall fun _ => (smooth_A hg ht i j).contDiffAt)
    (.of_forall fun _ => (smooth_Y2 (hg.smooth _ ht) _ i j).contDiffAt) ?_
  intro l r J K h h'
  rw [hI] at h'
  exact product_le (unscaled_A hg J (by omega) ht q i j) (hg.local_Y K ht q hq i j)
    (coeffConst_nonneg hg l) (localYConst_nonneg hg r) (P_pos _ _).le
    (le_wordCost hg (show l ≤ n by omega)).1 (le_wordCost hg (show r ≤ n by omega)).2.2
    (mul_nonneg (by norm_num) (fineRate_pos hs q.2).le) (coeff_growth_product hs q.2 h')

/-- The reaction term uses the same bound, since P² ≤ P. -/
theorem fine_reaction (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (fun p => g t p * g t p) q| ≤ productCost C n (1 - t) q := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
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
    (le_wordCost hg (show r ≤ n by omega)).2.1 (mul_nonneg (by norm_num) (fineRate_pos hs q.2).le)
    (reaction_growth_product hs q.2 h')

/-- Numerical constant in the improved estimate on the right hand side. -/
def fineRhsConst (C : ℕ → ℝ) (n : ℕ) : ℝ := (9 + 8 * π) * 2 ^ n * wordCost C n ^ 2 * 12

/-- Nonnegativity of the numerical constant. -/
theorem fineRhsConst_nonneg (C : ℕ → ℝ) (n : ℕ) : 0 ≤ fineRhsConst C n := by
  unfold fineRhsConst
  positivity

/-- The local improved bound on derivatives of the right hand side in §4.4. -/
theorem fine_rhs (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (hq : (1 - t) * D (bracket q.2) ≤ 1) :
    |mixed I 1 (movingRhs ε (1 - t) (g t)) q| ≤
      fineRhsConst C n * ε * P q.1 q.2 * fineRate (1 - t) q.2 := by
  rw [mixed_rhs hg I ht, abs_mul, abs_of_pos hg.pos]
  have h₁ := abs_sum_matrix (fine_entry hg I hI ht q hq)
  have h₂ := mul_le_mul_of_nonneg_left (fine_reaction hg I hI ht q)
    (show 0 ≤ 8 * π by positivity)
  calc
    _ ≤ ε * (9 * productCost C n (1 - t) q + 8 * π * productCost C n (1 - t) q) := by
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hg.pos.le
      rw [abs_mul, abs_of_pos (show 0 < 8 * π by positivity)]
      exact add_le_add h₁ h₂
    _ = _ := by unfold productCost fineRhsConst; ring

end Landau.Singularity
