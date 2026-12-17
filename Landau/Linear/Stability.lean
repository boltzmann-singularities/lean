module

public import Landau.Linear.Taylor

/-!
# Stability of a symmetric step under repeated differentiation

For §3.1 (`eq:delay`), this is the growth estimate replacing the Galerkin
energy estimate. `Controlled.stability` holds also after taking any
number of tangent lifts. Dilation reduces the bound to Taylor's inequality
on a compact set. Pairing opposite displacements eliminates the first
derivative of the weight, so the cost per step is quadratic in the
displacement radius, hence linear in the time step.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : ℝ} {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ}

/-- Uniform bound for finitely many continuous columns on a compact set. -/
theorem bound_columns {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y] {s : Set X}
    (hs : IsCompact s) {f : Fin 3 → X → Y} (hf : ∀ i, ContinuousOn (f i) s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ C := by
  choose B hB using fun i => hs.exists_bound_of_continuousOn (hf i)
  exact ⟨∑ i, |B i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun i x hx =>
    ((hB i x hx).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩

namespace Controlled

/-- A positive growth majorant on the current tangent space. -/
def majorant (c : Controlled a b V F) (z : E) : ℝ := 1 + (c.frame.gauge 0).val z

/-- The growth majorant never drops below one. -/
theorem one_le_majorant (c : Controlled a b V F) (z : E) : 1 ≤ c.majorant z :=
  le_add_of_nonneg_right ((c.frame.gauge 0).nonneg z)

/-- Positivity of the growth majorant. -/
theorem majorant_pos (c : Controlled a b V F) (z : E) : 0 < c.majorant z :=
  zero_lt_one.trans_le (c.one_le_majorant z)

/-- The growth majorant is locally bounded by continuity. -/
theorem continuous_majorant (c : Controlled a b V F) : Continuous c.majorant :=
  continuous_const.add (c.frame.gauge 0).smooth.continuous

private theorem normalise (c : Controlled a b V F) (z : E) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (c.frame.gauge 0).val (c.frame.scale r z) ≤ 1 ∧
      c.majorant z * r ^ (c.frame.gauge 0).degree = 1 ∧
      ∀ y, c.majorant z * (c.frame.gauge 0).val (c.frame.scale r y) = (c.frame.gauge 0).val y := by
  let g := c.frame.gauge 0
  let r := (c.majorant z)⁻¹ ^ ((g.degree : ℝ)⁻¹)
  have hpos := c.majorant_pos z
  have hn : g.degree ≠ 0 := by have := g.two_le; omega
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr hpos) _
  have he : r ^ g.degree = (c.majorant z)⁻¹ :=
    Real.rpow_inv_natCast_pow (inv_pos.mpr hpos).le hn
  have hle : r ≤ 1 := le_of_not_gt fun h =>
    (one_lt_pow₀ h hn).not_ge (he.trans_le (inv_le_one_of_one_le₀ (c.one_le_majorant z)))
  have hmul : c.majorant z * r ^ g.degree = 1 := by rw [he, mul_inv_cancel₀ hpos.ne']
  have hscale (y : E) : c.majorant z * g.val (c.frame.scale r y) = g.val y := by
    have h := g.hom r hr y
    rw [pow_zero, one_smul] at h
    rw [h, ← mul_assoc, hmul, one_mul]
  refine ⟨r, hr, hle, ?_, hmul, hscale⟩
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [hscale, mul_one]
  exact le_add_of_nonneg_left zero_le_one

private theorem second_bound (c : Controlled a b V F) {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc a b, ∀ z ∈ S, ∀ s : ℝ, |s| ≤ 1 →
      |second (c.frame.gauge 0).val (z + s • V i t z) (V i t z)| ≤ C := by
  let f := (c.frame.gauge 0).val
  let P := Icc a b ×ˢ S ×ˢ Icc (-1 : ℝ) 1
  let G (i : Fin 3) (p : ℝ × E × ℝ) :=
    second f (p.2.1 + p.2.2 • V i p.1 p.2.1) (V i p.1 p.2.1)
  have hc : ∀ i, ContinuousOn (G i) P := by
    intro i
    have hv : ContinuousOn (fun p : ℝ × E × ℝ => V i p.1 p.2.1) P :=
      (c.fields i).continuousOn.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
        (fun _ hp => ⟨hp.1, trivial⟩)
    have hz := continuous_snd.fst.continuousOn.add (continuous_snd.snd.continuousOn.smul hv)
    have hd : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      ((c.frame.gauge 0).smooth.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    exact ((hd.comp_continuousOn hz).clm_apply hv).clm_apply hv
  obtain ⟨C, hC, h⟩ := bound_columns (isCompact_Icc.prod (hS.prod isCompact_Icc)) hc
  refine ⟨C, hC, fun i t ht z hz s hs => ?_⟩
  exact (Real.norm_eq_abs _).symm.trans_le (h i (t, z, s) ⟨ht, hz, abs_le.mp hs⟩)

private theorem transfer {p n : ℕ} {M r C x : ℝ} (hp : p ≤ n) (hM : 0 ≤ M)
    (hr : 0 < r) (hr' : r ≤ 1) (hmul : M * r ^ n = 1) (h : |r ^ p * x| ≤ C) :
    |x| ≤ C * M := by
  rw [abs_mul, abs_of_pos (pow_pos hr _)] at h
  calc
    |x| = M * (r ^ n * |x|) := by rw [← mul_assoc, hmul, one_mul]
    _ ≤ M * (r ^ p * |x|) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr' hp) (abs_nonneg _)) hM
    _ ≤ C * M := (mul_le_mul_of_nonneg_left h hM).trans_eq (mul_comm _ _)

/-- Quadratic cost for opposite displacements and simultaneous control of
the inhomogeneous source by the same weight. -/
theorem stability (c : Controlled a b V F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ z, |F t z| ≤ C * c.majorant z ∧
      ∀ i, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        c.majorant (z + r • V i t z) + c.majorant (z + (-r) • V i t z) ≤
          2 * (1 + C * r ^ 2) * c.majorant z := by
  let g := c.frame.gauge 0
  obtain ⟨S, hS, hs⟩ := g.compact c.region c.compact
  obtain ⟨D, hD, hd⟩ := c.second_bound hS
  obtain ⟨A, ha⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
    (c.source.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
  let C := max A D
  have hC : 0 ≤ C := hD.trans (le_max_right _ _)
  refine ⟨C, hC, fun t ht z => ?_⟩
  have hm := (c.majorant_pos z).le
  by_cases hz : c.frame.base z ∈ c.region
  · obtain ⟨q, hq, hq1, hzq, hmul, hscl⟩ := c.normalise z
    have hy : c.frame.scale q z ∈ S :=
      hs _ hzq (fun _ => by rw [c.frame.fixed]; exact hz)
    constructor
    · apply transfer c.order_le hm hq hq1 hmul
      rw [← c.source_scale t ht q hq]
      exact (Real.norm_eq_abs _).symm.trans_le
        ((ha (t, c.frame.scale q z) ⟨ht, hy⟩).trans (le_max_left _ _))
    intro i r hr hr1
    have he := central_error g.smooth (c.frame.scale q z) (V i t (c.frame.scale q z))
      (A := 0) hr hC (fun s hsr => by
        rw [sub_zero]
        exact (hd i t ht _ hy s (hsr.trans hr1)).trans (le_max_right _ _))
    rw [mul_zero, sub_zero, c.field_scale i t ht q hq, ← map_smul, ← map_add,
      ← map_smul, ← map_add] at he
    have hpair := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hm
    rw [mul_sub, mul_add, hscl, hscl, mul_left_comm _ 2, hscl] at hpair
    change (1 + g.val _) + (1 + g.val _) ≤ 2 * (1 + C * r ^ 2) * (1 + g.val z)
    change g.val _ + g.val _ - 2 * g.val z ≤ (1 + g.val z) * (2 * C * r ^ 2) at hpair
    linarith only [hpair]
  · obtain ⟨hF, hV⟩ := c.supported t ht z hz
    refine ⟨by rw [hF, abs_zero]; exact mul_nonneg hC hm, fun i r _ _ => ?_⟩
    rw [hV i, smul_zero, smul_zero, add_zero]
    linarith only [mul_nonneg (mul_nonneg hC (sq_nonneg r)) hm]

end Controlled
end Landau.Linear
