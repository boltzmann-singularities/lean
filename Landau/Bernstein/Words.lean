module

public import Landau.Basic
public import Landau.Operators
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Calculus of words in Z and W

For the delayed equation `eq:delay`, the time of translation in the
coefficient differs from that of its input. The exact scaling
`mixed_scale` and `normBound_of_earlier` recover the same bound at the
current time. The spatial calculus uses actual iterated derivatives.
`mixed_hessian` commutes them with the velocity Hessian for `eq:comm`.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace Landau.Bernstein

variable {n : ℕ}

/-- Number of W factors contributed by a single derivative. -/
def cost (d : Direction) : ℕ := if d.1 then 1 else 0

/-- There is at most one W in a single factor. -/
theorem cost_le_one (d : Direction) : cost d ≤ 1 := by unfold cost; split <;> simp

/-- A word beginning with d. -/
def prepend (d : Direction) (I : Word n) : Word (n + 1) := Fin.cons d I

/-- Counting the W factors additively. -/
theorem wCount_eq_sum (I : Word n) : wCount I = ∑ i, cost (I i) := by
  simp [wCount, cost, Finset.sum_boole]

/-- Counting a new initial factor in a word. -/
@[simp] theorem wCount_prepend (d : Direction) (I : Word n) :
    wCount (prepend d I) = cost d + wCount I := by
  rw [wCount_eq_sum, Fin.sum_univ_succ, wCount_eq_sum]
  simp [prepend]

/-- A single factor contributes its individual cost. -/
@[simp] theorem wCount_single (d : Direction) : wCount ![d] = cost d := by
  simp [wCount_eq_sum]

/-- Empty words carry no W. -/
@[simp] theorem wCount_empty (I : Word 0) : wCount I = 0 := by simp [wCount]

/-- The number of W factors does not exceed the derivative order. -/
theorem wCount_le (I : Word n) : wCount I ≤ n := by
  simpa only [wCount, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => (I i).1 = true))

/-- Decompose a nonempty word without moving any positions. -/
theorem exists_prepend (I : Word (n + 1)) : ∃ d : Direction, ∃ J : Word n, I = prepend d J := by
  exact ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩

/-- Changing the remaining time by a factor r scales a mixed derivative by rʲ. -/
theorem mixed_scale (I : Word n) (r s : ℝ) (g : Phase → ℝ) (q : Phase) :
    mixed I (r * s) g q = r ^ wCount I * mixed I s g q := by
  have hd : dir (r * s) ∘ I = fun i => (if (I i).1 then r else 1) • (dir s ∘ I) i := by
    ext i
    all_goals simp only [Function.comp_apply, dir]; split <;> simp [mul_smul]
  unfold mixed
  rw [hd, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  simp [wCount, ← Finset.prod_filter]

/-- Factor all time dependence out of the directions. -/
theorem mixed_eq_pow (I : Word n) (s : ℝ) (g : Phase → ℝ) (q : Phase) :
    mixed I s g q = s ^ wCount I * mixed I 1 g q := by
  simpa only [mul_one] using mixed_scale I s 1 g q

/-- The time ratio also scales the local derivative cost, with the correct inequality. -/
theorem lam_scale_le {r : ℝ} (hr : r ≤ 1) (s : ℝ) (q : Phase) :
    r * lam s q.1 q.2 ≤ lam (r * s) q.1 q.2 := by
  unfold lam
  linarith only [hr]

/-- Transferring the entire derivative bound to a smaller remaining time.
This proves the delay comparison in §3.1. -/
theorem normBound_of_earlier {k : ℕ} {s s' N : ℝ} {g : Phase → ℝ}
    (hs : 0 ≤ s) (hs' : 0 < s') (hle : s ≤ s') (hN : 0 ≤ N) (hg : NormBound k s' N g) :
    NormBound k s N g := by
  let r := s / s'
  have hr : 0 ≤ r := div_nonneg hs hs'.le
  have hr' : r ≤ 1 := (div_le_one hs').mpr hle
  have he : r * s' = s := div_mul_cancel₀ s hs'.ne'
  intro n hn I q
  have hcost := lam_scale_le hr' s' q
  rw [← he, mixed_scale, abs_mul, abs_of_nonneg (pow_nonneg hr _)]
  refine (mul_le_mul_of_nonneg_left (hg hn I q) (pow_nonneg hr _)).trans ?_
  have hpos := zero_lt_one.trans_le (one_le_lam hs'.le q.1 q.2)
  calc
    _ = N * (P q.1 q.2 * (r * lam s' q.1 q.2) ^ wCount I) := by
      rw [weight, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hr hpos.le) hcost _) (P_pos _ _).le) hN

/-- Constant direction derivative of a scalar field. -/
def directional (v : Phase) (g : Phase → ℝ) (q : Phase) : ℝ := fderiv ℝ g q v

/-- Evaluation on a fixed direction preserves smoothness. -/
theorem directional_smooth (v : Phase) {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (directional v g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- A directional second derivative is the ordinary Hessian of the field. -/
theorem directional_twice (v w : Phase) {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g) (q : Phase) :
    directional v (directional w g) q = fderiv ℝ (fderiv ℝ g) q v w := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  unfold directional
  rw [fderiv_clm_apply (hd q) (differentiableAt_const w)]
  simp

/-- Constant directions commute on smooth phase fields. -/
theorem directional_comm (v w : Phase) {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g) :
    directional v (directional w g) = directional w (directional v g) := by
  funext q
  rw [directional_twice v w hg, directional_twice w v hg]
  exact hg.contDiffAt.isSymmSndFDerivAt (by simp) v w

/-- A derivative of order zero simply evaluates the field. -/
@[simp] theorem mixed_zero (I : Word 0) (s : ℝ) (g : Phase → ℝ) : mixed I s g = g := rfl

/-- A single direction gives the corresponding first derivative. -/
@[simp] theorem mixed_single (d : Direction) (s : ℝ) (g : Phase → ℝ) :
    mixed ![d] s g = directional (dir s d) g := by
  funext q
  simp [mixed, directional]

/-- Evaluating a mixed derivative recursively by peeling the first factor. -/
theorem mixed_cons (d : Direction) (I : Word n) (s : ℝ) {g : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    mixed (prepend d I) s g = directional (dir s d) (mixed I s g) := by
  funext q
  have hd := hg.differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n) q
  unfold mixed directional
  rw [hd.iteratedFDeriv_succ_apply_left']
  have he : Fin.tail (dir s ∘ prepend d I) = dir s ∘ I := by
    funext i
    simp [prepend, Fin.tail]
  rw [he]
  simp [prepend]

/-- All mixed derivatives of a smooth field are smooth. -/
theorem mixed_smooth (I : Word n) (s : ℝ) {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (mixed I s g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    obtain ⟨d, J, rfl⟩ := exists_prepend I
    rw [mixed_cons d J s hg]
    exact directional_smooth _ (ih J)

/-- Passing an arbitrary fixed directional derivative through a word. -/
theorem mixed_directional (I : Word n) (s : ℝ) (v : Phase) {g : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    mixed I s (directional v g) = directional v (mixed I s g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨d, J, rfl⟩ := exists_prepend I
    rw [mixed_cons d J s (directional_smooth v hg), ih J, mixed_cons d J s hg,
      directional_comm _ _ (mixed_smooth J s hg)]

/-- Commutation with each component of the velocity Hessian in `eq:comm`. -/
theorem mixed_hessian (I : Word n) (s : ℝ) (v w : Phase) {g : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    mixed I s (fun p => fderiv ℝ (fderiv ℝ g) p v w) =
      fun p => fderiv ℝ (fderiv ℝ (mixed I s g)) p v w := by
  rw [← funext (directional_twice v w hg), mixed_directional I s v (directional_smooth w hg),
    mixed_directional I s w hg, funext (directional_twice v w (mixed_smooth I s hg))]

/-- Additivity of mixed derivatives. -/
theorem mixed_add (I : Word n) (s : ℝ) {g h : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (q : Phase) :
    mixed I s (fun p => g p + h p) q = mixed I s g q + mixed I s h q := by
  unfold mixed
  rw [fun_iteratedFDeriv_add_apply (hg.contDiffAt.of_le (by simp)) (hh.contDiffAt.of_le (by simp))]
  rfl

/-- Subtracting a time-independent profile commutes with forming the spatial word. -/
theorem mixed_sub (I : Word n) (s : ℝ) {g h : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (q : Phase) :
    mixed I s (fun p => g p - h p) q = mixed I s g q - mixed I s h q := by
  unfold mixed
  rw [fun_iteratedFDeriv_sub_apply (hg.contDiffAt.of_le (by simp)) (hh.contDiffAt.of_le (by simp))]
  rfl

/-- Pulling out the amplitude or other scalar constants. -/
theorem mixed_const_mul (I : Word n) (s c : ℝ) {g : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (q : Phase) :
    mixed I s (fun p => c * g p) q = c * mixed I s g q := by
  unfold mixed
  rw [show (fun p => c * g p) = c • g from rfl,
    iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by simp))]
  rfl

/-- Distribution over finite sums, including the entries of a matrix contraction. -/
theorem mixed_sum (I : Word n) (s : ℝ) {ι : Type*} (F : Finset ι) (g : ι → Phase → ℝ)
    (hg : ∀ i ∈ F, ContDiff ℝ ∞ (g i)) (q : Phase) :
    mixed I s (fun p => ∑ i ∈ F, g i p) q = ∑ i ∈ F, mixed I s (g i) q := by
  unfold mixed
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (hg i hi).contDiffAt.of_le (by simp))]
  exact sum_apply _ _ _

end Landau.Bernstein
