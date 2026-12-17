module

public import Landau.Linear.Definitions
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dilations on iterated tangent spaces

For the linear step of §3.1 (`eq:delay`) we use symmetric finite differences
along the vector fields. A derivative in a variable direction is another
such problem on the tangent space. This replaces the Fourier projection and
the differentiated energy estimate of the manuscript.

Under one differentiation a dilation `δ r` becomes
`(x, v) ↦ (δ r x, r • δ r v)`. Thus some coordinates of higher tangent
spaces scale faster than others. A smooth nonnegative homogeneous
`Gauge` allows estimates on a compact set to control growth in all
these coordinates at once. The construction uses ordinary products of
normed spaces throughout, with no smoothness assumed of the product norm.
-/

@[expose] public section

noncomputable section
open Set Metric
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth homogeneous weight with bounded unit sublevel over a compact base.
The shift `k` records additional factors of the dilation parameter. -/
structure Gauge (π : E →L[ℝ] Phase) (δ : ℝ → E →L[ℝ] E) (k : ℕ) where
  /-- Degree of the weight. -/
  degree : ℕ
  /-- Degrees at least two provide room to bound the lifted source. -/
  two_le : 2 ≤ degree
  /-- The homogeneous part of the weight. -/
  val : E → ℝ
  /-- Nonnegativity everywhere. -/
  nonneg : ∀ z, 0 ≤ val z
  /-- Spatial smoothness. -/
  smooth : ContDiff ℝ ∞ val
  /-- Homogeneity with respect to the shifted dilation. -/
  hom : ∀ (r : ℝ), 0 < r → ∀ z, val (r ^ k • δ r z) = r ^ degree * val z
  /-- For positive shifts all coordinates are controlled. At shift zero only
  the additional tangent coordinates need to be controlled. -/
  compact : ∀ K : Set Phase, IsCompact K → ∃ S : Set E, IsCompact S ∧
    ∀ z, val z ≤ 1 → (k = 0 → π z ∈ K) → z ∈ S

/-- A family of dilations on a space lying over phase space. -/
structure Dilation (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Projection onto the original phase coordinates. -/
  base : E →L[ℝ] Phase
  /-- Linear maps which rescale the tangent coordinates. -/
  scale : ℝ → E →L[ℝ] E
  /-- The dilation does not change the underlying point. -/
  fixed : ∀ r z, base (scale r z) = base z
  /-- Smooth weights for the dilation and its shifts. -/
  gauge : ∀ k, Gauge base scale k

namespace Dilation

/-- For positive shifts the sum of Euclidean squares controls the entire phase point. -/
def phaseGauge (k : ℕ) :
    Gauge (ContinuousLinearMap.id ℝ Phase) (fun _ => ContinuousLinearMap.id ℝ Phase) k := by
  by_cases hk : k = 0
  · exact ⟨2, le_rfl, fun _ => 0, fun _ => le_rfl, contDiff_const,
      fun _ _ _ => (mul_zero _).symm, fun K hK => ⟨K, hK, fun _ _ hx => hx hk⟩⟩
  refine ⟨k * 2, Nat.mul_le_mul_right 2 (Nat.one_le_iff_ne_zero.mpr hk),
    fun z => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2, fun _ => by positivity,
    (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ), ?_, ?_⟩
  · intro r hr z
    change ‖r ^ k • z.1‖ ^ 2 + ‖r ^ k • z.2‖ ^ 2 =
      r ^ (k * 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _), pow_mul,
      mul_pow, mul_pow, mul_add]
  · intro K hK
    refine ⟨closedBall 0 1, isCompact_closedBall _ _, fun z hz _ => ?_⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (le_of_not_gt fun h => by nlinarith [sq_nonneg ‖z.2‖])
      (le_of_not_gt fun h => by nlinarith [sq_nonneg ‖z.1‖])

/-- The initial phase space has no tangent variables. -/
def phase : Dilation Phase :=
  ⟨ContinuousLinearMap.id ℝ Phase, fun _ => ContinuousLinearMap.id ℝ Phase,
    fun _ _ => rfl, phaseGauge⟩

/-- Projection from the next tangent space. -/
def liftBase (d : Dilation E) : E × E →L[ℝ] Phase :=
  d.base.comp (ContinuousLinearMap.fst ℝ E E)

/-- Tangent dilation. The new direction gets one additional factor of `r`. -/
def liftScale (d : Dilation E) (r : ℝ) : E × E →L[ℝ] E × E :=
  (d.scale r).prodMap (r • d.scale r)

/-- One summand of a lifted weight controls its base component. -/
theorem left_le_one {x y : ℝ} {m n : ℕ} (hm : 2 ≤ m) (hy : 0 ≤ y)
    (h : x ^ m + y ^ n ≤ 1) : x ≤ 1 := by
  by_contra! hx
  have him := one_lt_pow₀ hx (show m ≠ 0 by omega)
  linarith only [him, h, pow_nonneg hy n]

/-- Combine the weights at adjacent shifts by taking powers of equal degree. -/
def liftGauge (d : Dilation E) (k : ℕ) : Gauge d.liftBase d.liftScale k := by
  let g := d.gauge k
  let h := d.gauge (k + 1)
  refine ⟨g.degree * h.degree, le_trans (show 2 ≤ 2 * 2 by decide) (Nat.mul_le_mul g.two_le h.two_le),
    fun z => g.val z.1 ^ h.degree + h.val z.2 ^ g.degree,
    fun _ => add_nonneg (pow_nonneg (g.nonneg _) _) (pow_nonneg (h.nonneg _) _),
    ((g.smooth.comp contDiff_fst).pow _).add ((h.smooth.comp contDiff_snd).pow _), ?_, ?_⟩
  · intro r hr z
    change g.val (r ^ k • d.scale r z.1) ^ h.degree +
      h.val (r ^ k • r • d.scale r z.2) ^ g.degree = _
    rw [smul_smul, ← pow_succ, g.hom r hr, h.hom r hr, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, Nat.mul_comm h.degree g.degree, mul_add]
  · intro K hK
    obtain ⟨A, hA, ha⟩ := g.compact K hK
    obtain ⟨B, hB, hb⟩ := h.compact K hK
    refine ⟨A ×ˢ B, hA.prod hB, fun z hz hbase => ?_⟩
    exact ⟨ha _ (left_le_one h.two_le (h.nonneg _) hz) hbase,
      hb _ (left_le_one g.two_le (g.nonneg _) ((add_comm _ _).trans_le hz))
        (fun hzero => (Nat.succ_ne_zero k hzero).elim)⟩

/-- Adding a tangent direction preserves the existence of smooth weights. -/
def lift (d : Dilation E) : Dilation (E × E) :=
  ⟨d.liftBase, d.liftScale, fun r z => d.fixed r z.1, d.liftGauge⟩

/-- Each lift at least doubles the degree of its weight. -/
theorem lift_degree (d : Dilation E) (k : ℕ) :
    (d.gauge k).degree * 2 ≤ (d.lift.gauge k).degree :=
  Nat.mul_le_mul_left _ (d.gauge (k + 1)).two_le

end Dilation
end Landau.Linear
