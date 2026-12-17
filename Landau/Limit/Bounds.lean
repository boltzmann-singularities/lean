module

public import Landau.Bernstein.Uniform
public import Landau.Diffusion.Slab
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Equicontinuity up to the initial time

For the compactness argument in §3.3, we use (3.1)–(3.2) on arbitrary
closed cylinders before the focus. Constants here depend on the cylinder
and order but are independent of the cut-off index. The bound on the
next spatial derivative and the equation bound both variations of the
full Fréchet derivative, including the time variation.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Landau.Limit

/-- Space of order-k spatial derivatives of the distribution function. -/
abbrev Jet (k : ℕ) := Phase [×k]→L[ℝ] ℝ

/-- A derivative evaluated on a time-space cylinder. -/
def jet (k : ℕ) (g : ℝ → Phase → ℝ) (p : ℝ × Phase) : Jet k :=
  iteratedFDeriv ℝ k (g p.1) p.2

/-- Compact cylinder from time zero to T, including the spatial boundary. -/
def box (T R : ℝ) : Set (ℝ × Phase) := Icc 0 T ×ˢ closedBall 0 R

/-- Compactness uses finite-dimensionality of phase space. -/
theorem compact_box (T R : ℝ) : IsCompact (box T R) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

/-- Local operator norm bound obtained by unscaling (3.1). -/
def jetBound (k : ℕ) (T R N : ℝ) :=
  6 ^ k * ((1 - T)⁻¹ ^ k * localFactor (1 - T) R N k)

variable {ε T R t S N : ℝ} {k n : ℕ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {q : Phase}

/-- Specialise the translated estimate to zero translation. -/
theorem norm_jet (hT : T < 1) (ht : t ∈ Icc (0 : ℝ) T) (hq : q ∈ closedBall (0 : Phase) R)
    (h : NormBound k (1 - t) N (g t)) : ‖jet k g (t, q)‖ ≤ jetBound k T R N := by
  rw [mem_closedBall, dist_zero_right] at hq
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr (ht.2.trans_lt hT), sub_le_self _ ht.1⟩
  simpa [shift, jet, jetBound] using
    h.iteratedFDeriv_shift_le hs (sub_pos.mpr hT) (sub_le_sub_left ht.2 1) le_rfl hq 0

/-- Bound for the loss in (3.2), uniform on a pre-focusing slab. -/
theorem rate_le (hT : T < 1) (ht : t ≤ T) (v : Vel) :
    Rate (1 - t) v ≤ 1 + (1 - T) ^ (-(1 / 2 : ℝ)) := by
  refine (min_le_right _ _).trans ?_
  have hs : 0 < 1 - t := sub_pos.mpr (ht.trans_lt hT)
  refine (mul_le_of_le_one_left (show 0 ≤ 1 + (1 - t) ^ (-(1 / 2 : ℝ)) by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (by norm_num))).trans ?_
  exact add_le_add_right
    (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hT) (sub_le_sub_left ht 1) (by norm_num)) _

/-- A single bound for all orders at most k of the approximate time derivative. -/
def timeBound (k : ℕ) (T ε : ℝ) (C : ℕ → ℝ) :=
  (∑ m ∈ Finset.range (k + 1), C m) * ε * (1 + (1 - T) ^ (-(1 / 2 : ℝ)))

/-- Rephrase (3.2) as a spatial norm bound on the right-hand side. -/
theorem rhs_norm (hg : UniformApproximation ε n S C g) (hT : T < 1) (hS : T ≤ S)
    (ht : t ∈ Icc (0 : ℝ) T) (k : ℕ) :
    NormBound k (1 - t) (timeBound k T ε C) (delayedRhs ε n g t) := by
  intro m hm I q
  have hC (m : ℕ) : 0 ≤ C m := zero_le_one.trans (hg.one_le m)
  have hw := (weight_pos (wCount I) (sub_nonneg.mpr (ht.2.trans hT.le)) q.1 q.2).le
  have hc := Finset.single_le_sum (f := C) (fun m _ => hC m)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  refine (hg.rhs I _ (Icc_subset_Icc_right hS ht) q).trans ?_
  refine (mul_le_mul_of_nonneg_left (rate_le hT ht.2 _)
    (mul_nonneg (mul_nonneg (hC m) hg.pos.le) hw)).trans ?_
  rw [mul_right_comm _ (weight _ _ _ _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hg.pos.le) (by positivity)) hw

/-- Uniform spatial Lipschitz estimate on one ball and pre-focusing slab. -/
theorem jet_space (hg : UniformApproximation ε n S C g) (hT : T < 1) (hS : T ≤ S)
    (ht : t ∈ Icc (0 : ℝ) T) {x y : Phase} (hx : x ∈ closedBall (0 : Phase) R)
    (hy : y ∈ closedBall (0 : Phase) R) (k : ℕ) :
    dist (jet k g (t, x)) (jet k g (t, y)) ≤ jetBound (k+1) T R (C (k+1)) * dist x y := by
  have ht' := Icc_subset_Icc_right hS ht
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall (0 : Phase) R).norm_image_sub_le_of_norm_fderiv_le
    (f := iteratedFDeriv ℝ k (g t)) (𝕜 := ℝ)
    (fun z _ => (hg.smooth.smooth _ ht').differentiable_iteratedFDeriv (m := k) (by exact_mod_cast (WithTop.coe_lt_top k)) z)
    (fun z hz => by
      rw [norm_fderiv_iteratedFDeriv]
      exact norm_jet (g := g) hT ht hz (hg.norm _ _ ht')) hy hx

/-- Time Lipschitz estimate at a fixed spatial point. -/
theorem jet_time (hg : UniformApproximation ε n S C g) (hT : T < 1) (hS : T ≤ S)
    {u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T)
    (hq : q ∈ closedBall (0 : Phase) R) (k : ℕ) :
    dist (jet k g (t, q)) (jet k g (u, q)) ≤
      jetBound k T R (timeBound k T ε C) * dist t u := by
  rw [dist_eq_norm, dist_eq_norm]
  have he := hg.smooth.hasDerivWithinAt_iteratedFDeriv hg.rhs_smooth hg.equation k
  exact (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => iteratedFDeriv ℝ k (g r) q)
    (f' := fun r => iteratedFDeriv ℝ k (delayedRhs ε n g r) q)
    (fun r hr => (he _ (Icc_subset_Icc_right hS hr) q).mono (Icc_subset_Icc_right hS))
    (fun r hr => norm_jet (g := delayedRhs ε n g) hT hr hq (rhs_norm hg hT hS hr _)) hu ht

/-- A common Lipschitz constant for the full spatial jet, once the horizon
of the approximation includes the cylinder. -/
theorem jet_lipschitz (hT : T < 1) (R ε : ℝ) (C : ℕ → ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n S g}, UniformApproximation ε n S C g → T ≤ S →
      ∀ p ∈ box T R, ∀ p' ∈ box T R, dist (jet k g p) (jet k g p') ≤ B * dist p p' := by
  let X := jetBound (k+1) T R (C (k+1))
  let Y := jetBound k T R (timeBound k T ε C)
  refine ⟨|X| + |Y| + 1, by positivity, ?_⟩
  rintro n S g hg hS ⟨t, x⟩ hx ⟨u, y⟩ hy
  refine (dist_triangle _ (jet k g (t, y)) _).trans ?_
  rw [Prod.dist_eq, add_mul, add_mul]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact add_le_add
    ((jet_space hg hT hS hx.1 hx.2 hy.2 k).trans
      (mul_le_mul (le_abs_self X) (le_max_right _ _) dist_nonneg (abs_nonneg _)))
    ((jet_time hg hT hS hx.1 hy.1 hy.2 k).trans
      (mul_le_mul (le_abs_self Y) (le_max_left _ _) dist_nonneg (abs_nonneg _)))

end Landau.Limit
