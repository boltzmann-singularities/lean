module

public import BoltzmannBlowup.Fluid.LerayAveraging.Variation

/-!
# Compactness of the slow tests on a finite mesh

For the projected velocity in Remark 4 of `sec:conclude`, the mesh is
held fixed in the small Knudsen number limit. The integrated part of
the variation estimate then costs the square root of the mesh size,
which can be chosen arbitrarily small.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy

variable {A B C U δ : ℝ} {N k : ℕ} {g L : ℕ → ℝ → ℝ}

private def grid (U : ℝ) (N k : ℕ) : ℝ := k * (U / N)

private theorem grid_last (U : ℝ) (hN : 0 < N) : grid U N N = U :=
  mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)

private theorem grid_mono (hU : 0 < U) (N : ℕ) : Monotone (grid U N) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity : 0 ≤ U / (N:ℝ))

private theorem grid_mem (hU : 0 < U) (hN : 0 < N) (hk : k ≤ N) :
    grid U N k ∈ Icc 0 U :=
  ⟨by unfold grid; positivity, ((grid_mono hU N) hk).trans_eq (grid_last U hN)⟩

private theorem grid_sum (hU : 0 < U) (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Integrable f (times U)) :
    (∑ k ∈ Finset.range N, ∫ t in Icc (grid U N k) (grid U N (k+1)), f t) =
      ∫ t, f t ∂times U := by
  have hle (k) := grid_mono hU N (Nat.le_succ k)
  have hi (k) (hk : k < N) : IntervalIntegrable f volume (grid U N k) (grid U N (k+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hle k)]
    exact hf.mono_measure (Measure.restrict_mono_set volume (Icc_subset_Icc
      (grid_mem hU hN hk.le).1 (grid_mem hU hN hk).2))
  have he : grid U N 0 = 0 := by simp [grid]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hle _)]
  rw [intervalIntegral.sum_integral_adjacent_intervals hi, he, grid_last U hN,
    intervalIntegral.integral_of_le hU.le, ← integral_Icc_eq_integral_Ioc]

private theorem grid_bound (hU : 0 < U) (hN : 0 < N)
    {f u E : ℝ → ℝ} (hA : 0 < A) (hf : SquareBound (times U) f A)
    (hi : Integrable (fun t => f t * u t) (times U)) (hB : ∀ t ∈ Icc 0 U, |u t| ≤ B)
    (hδ : 0 ≤ δ) (hE : ∀ t, 0 ≤ E t) (he : Integrable E (times U))
    (hC : (∫ t, E t ∂times U) ≤ C)
    (hv : ∀ a ∈ Icc 0 U, ∀ b ∈ Icc 0 U, a ≤ b →
      |u b - u a| ≤ δ + ∫ r in Icc a b, E r) :
    |∫ t, f t * u t ∂times U| ≤
      (∑ k ∈ Finset.range N,
        B * |∫ t in Icc (grid U N k) (grid U N (k+1)), f t|) +
      Real.sqrt (A * (U / N)) * (N * δ + C) := by
  let a := grid U N
  have hcell (k) (hk : k ∈ Finset.range N) :
      |∫ t in Icc (a k) (a (k+1)), f t * u t| ≤
        B * |∫ t in Icc (a k) (a (k+1)), f t| +
          Real.sqrt (A * (U / N)) * (δ + ∫ t in Icc (a k) (a (k+1)), E t) := by
    have hk' := Finset.mem_range.mp hk
    have ha := grid_mem hU hN hk'.le
    have hb := grid_mem hU hN hk'
    have hab := grid_mono hU N (Nat.le_succ k)
    have ht (t) (ht : t ∈ Icc (a k) (a (k+1))) :=
      hv _ ha _ (Icc_subset_Icc ha.1 hb.2 ht) ht.1
    have hh : grid U N (k+1) - grid U N k = U / N := by simp [grid]; ring
    simpa only [hh] using variation_cell ha hb hab hA hf hi (hB _ ha) hδ hE he ht
  rw [← grid_sum hU hN hi]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
  unfold a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, grid_sum hU hN he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hC _) (Real.sqrt_nonneg _)) _

/-- A slow family of bounded probes pairs to zero with every bounded weakly null sequence. -/
theorem Slow.test (hL : Slow U L) (hg : WeakNull U g) (hU : 0 < U) :
    Tendsto (fun n => ∫ t, g n t * L n t ∂times U) atTop (𝓝 0) := by
  obtain ⟨A, hA, hf⟩ := hg.bounded
  obtain ⟨B, _, hB⟩ := hL.bounded
  obtain ⟨δ, E, C, ht, hδ, hE, hi, hC, hv⟩ := hL.variation
  have hl (n) : Integrable (fun t => g n t * L n t) (times U) :=
    ((hf n).memLp.integrable (by norm_num)).mul_bdd (hL.meas n) (c := B)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hB n t ht)
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hlim : Tendsto (fun N : ℕ => Real.sqrt (A * (U / N)) * C) atTop (𝓝 0) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat U).const_mul A).sqrt.mul_const C)
  obtain ⟨N,hN,hη'⟩ := ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds hη))).exists
  have hz : Tendsto (fun n => ∑ k ∈ Finset.range N,
      B * |∫ t in Icc (grid U N k) (grid U N (k+1)), g n t|) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range N) (M := ℝ)]
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simpa using ((hg.interval (grid_mem hU hN hk'.le) (grid_mem hU hN hk')).abs.const_mul B)
  have ht' := hz.add (((ht.const_mul (N : ℝ)).add_const C).const_mul (Real.sqrt (A * (U / N))))
  simp only [mul_zero, zero_add] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds hη')] with n hn
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (grid_bound hU hN hA (hf n) (hl n) (hB n) (hδ n)
    (hE n) (hi n) (hC n) (hv n)) hn

end BoltzmannBlowup.Fluid.LerayAveraging
