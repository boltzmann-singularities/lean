module

public import Boltzmann.Data.Consequences
public import Boltzmann.Uniqueness.Contact

/-!
# Strong convergence on the slab

The compactness argument in §5, `eq:uniform` (4.6), gives locally uniform
convergence of every phase tensor. The common envelope then gives global uniform
convergence after an arbitrarily small loss in its exponent. Applying the Fourier
estimate to the differences yields strong convergence uniformly in time in every
phase Sobolev space.

These refinements are `PhaseConverges.weighted` and
`UniformPhaseLimit.strong_sobolev`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Filter Topology Metric
open scoped ContDiff

private theorem W_positive_min (p R : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖(x, v)‖ ≤ R → m ≤ W p t x v := by
  let B := Icc (0 : ℝ) 2 ×ˢ closedBall (0 : Vel × Vel) R
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hv := bracket_contDiff.continuous
  have hc : Continuous (fun z : ℝ × Vel × Vel => W p z.1 z.2.1 z.2.2) := by
    unfold W H
    exact ((hv.comp continuous_snd.snd).rpow_const
      (fun _ => Or.inl (bracket_pos _).ne')).mul ((hv.comp
        (show Continuous (fun z : ℝ × Vel × Vel => Y z.1 z.2.1 z.2.2) by
          unfold Y; fun_prop)).rpow_const (fun _ => Or.inl (bracket_pos _).ne'))
  obtain ⟨d, hd, hz⟩ := hB.exists_forall_le' hc.continuousOn (fun z _ => W_pos p z.1 z.2.1 z.2.2)
  exact ⟨d, hd, fun t ht x v h => hz (t, x, v)
    ⟨ht, mem_closedBall_zero_iff.mpr h⟩⟩

private theorem W_tail {B δ ξ : ℝ} (hB : 0 ≤ B) (hd : 0 < δ) (hξ : 0 < ξ) (p : ℝ) :
    ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, R ≤ ‖(x, v)‖ →
      B * W p t x v ≤ δ * W (p - ξ) t x v := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hξ).eventually (eventually_ge_atTop (B * 4 ^ ξ / δ)))
  refine ⟨R, fun t ht x v h => ?_⟩
  have hu : R ≤ phaseRadius (x, v) := by
    apply h.trans
    rw [Prod.norm_def]
    change max ‖x‖ ‖v‖ ≤ 1 + ‖x‖ + ‖v‖
    exact max_le (by linarith [norm_nonneg v]) (by linarith [norm_nonneg x])
  have hr := (div_le_iff₀' hd).mp (hR _ hu)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le (one_le_phaseRadius (x, v))) ξ)
  rw [mul_left_comm, ← mul_assoc _ δ, mul_comm _ δ]
  apply (mul_le_mul_of_nonneg_left (phase_power_mul_W_le _ hξ.le ht x v) hB).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (W_pos _ _ _ _).le

namespace PhaseConverges
variable {F : ℕ → Gas} {f : Gas} {p B δ ξ a : ℝ} {j : ℕ}

/-- The common envelope controls the difference at the same derivative order. -/
theorem difference (h : PhaseConverges F f)
    (hb : ∀ n, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖phaseD j (F n) t x v‖ ≤ B * W p t x v)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    ‖phaseD j (F n) t x v - phaseD j f t x v‖ ≤ (B + B) * W p t x v := by
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb n t ht x v)
    (le_of_tendsto (h.phase_at j ht x v).norm (Eventually.of_forall fun k => hb k t ht x v)))

/-- Uniform convergence in every weaker polynomial weight follows from
locally uniform convergence with the original weight. -/
theorem weighted (h : PhaseConverges F f) (hξ : 0 < ξ) (hd : 0 < δ) (hB : 0 ≤ B)
    (hb : ∀ n, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖phaseD j (F n) t x v‖ ≤ B * W p t x v) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j (F n) t x v - phaseD j f t x v‖ ≤ δ * W (p - ξ) t x v := by
  obtain ⟨R, htail⟩ := W_tail (add_nonneg hB hB) hd hξ p
  obtain ⟨m, hm, hmin⟩ := W_positive_min (p - ξ) R
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).prod
    (isCompact_closedBall (0 : Vel × Vel) R)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((h j).mono (prod_mono Subset.rfl (subset_univ _)))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (δ * m) (by positivity)] with n hn t ht x v
  rcases le_total R ‖(x, v)‖ with hfar | hnear
  · exact (h.difference hb n ht x v).trans (htail t ht x v hfar)
  have hloc := hn (t, x, v) ⟨ht, mem_closedBall_zero_iff.mpr hnear⟩
  rw [dist_comm, dist_eq_norm] at hloc
  exact hloc.le.trans (mul_le_mul_of_nonneg_left (hmin t ht x v hnear) hd.le)


/-- Weighted control of all tensors upgrades compactness to convergence in
every fixed Sobolev order, uniformly on the whole time slab. -/
theorem strong_sobolev (h : PhaseConverges F f) (hp : 5 < p) (ha : 0 ≤ a)
    (hF : PhaseSmooth F) (hf : ∀ t ∈ Icc (0 : ℝ) 2,
      ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (hb : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j (F n) t x v‖ ≤ B * W p t x v) :
    (∀ n, ∀ t ∈ Icc (0 : ℝ) 2,
      MemSobolev a (fun z => F n t z.1 z.2 - f t z.1 z.2)) ∧
    TendstoUniformlyOn (fun n t =>
      phaseNorm a (fun z => F n t z.1 z.2 - f t z.1 z.2)) (fun _ => 0)
      atTop (Icc (0 : ℝ) 2) := by
  choose B hB hW using hb
  let m := ⌈2 * a + 4⌉₊
  have hm : 2 * a + 4 ≤ m := Nat.le_ceil _
  have htensor (j n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (z : Vel × Vel) :
      ‖iteratedFDeriv ℝ j (fun y : Vel × Vel => F n t y.1 y.2 - f t y.1 y.2) z‖ ≤
        (B j + B j) * W p t z.1 z.2 := by
    change ‖phaseD j (F n - f) t z.1 z.2‖ ≤ _
    rw [phaseD_sub_of_contDiff (hF _ t ht) (hf t ht)]
    exact h.difference (hW j) n ht _ _
  refine ⟨fun n t ht => (sobolev_slice_of_W (by linarith : 3 < p) ha hm
    ((hF _ t ht).sub (hf t ht)) (fun j => add_nonneg (hB j) (hB j))
    (fun j => htensor j n t ht)).1, ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro r hr
  let D := 2 ^ m * (weightMass (p - 2) + weightMass (p - 2)) *
    Real.sqrt (∫ w, frequencyTail w)
  let δ := r / (|D| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : δ * D < r := by
    apply (mul_lt_mul_of_pos_left ((le_abs_self D).trans_lt
      (lt_add_of_pos_right _ zero_lt_one)) hd).trans_eq
    exact div_mul_cancel₀ _ (by positivity)
  let C (j : ℕ) := if j = 0 ∨ j = m then δ else B j + B j
  have hC (j : ℕ) : 0 ≤ C j := by
    unfold C
    split
    · exact hd.le
    · exact add_nonneg (hB j) (hB j)
  have hlim (j : ℕ) := h.weighted (by norm_num : (0 : ℝ) < 2) hd (hB j) (hW j)
  filter_upwards [hlim 0, hlim m] with n hn₀ hnm t ht
  have hu (j : ℕ) (z : Vel × Vel) :
      ‖iteratedFDeriv ℝ j (fun y : Vel × Vel => F n t y.1 y.2 - f t y.1 y.2) z‖ ≤
        C j * W (p - 2) t z.1 z.2 := by
    unfold C
    split
    · next hj =>
      change ‖phaseD j (F n - f) t z.1 z.2‖ ≤ _
      rw [phaseD_sub_of_contDiff (hF _ t ht) (hf t ht)]
      rcases hj with rfl | rfl
      · exact hn₀ _ ht _ _
      · exact hnm _ ht _ _
    · exact (htensor j n t ht z).trans (mul_le_mul_of_nonneg_left
        (Uniqueness.W_le_weaken (by norm_num : (0 : ℝ) ≤ 2) _ _ _ _)
        (add_nonneg (hB j) (hB j)))
  rw [dist_zero_left, phaseNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (sobolev_slice_of_W (by linarith : 3 < p - 2) ha hm
    ((hF n t ht).sub (hf t ht)) hC hu).2.trans_lt
  apply lt_of_eq_of_lt _ hsmall
  unfold frequencyBound D
  simp only [C, true_or, or_true, ite_true]
  ring

end PhaseConverges

/-- Strong convergence for the sequence selected from the regularised
solutions by §5. The same subsequence works simultaneously for all a. -/
theorem UniformPhaseLimit.strong_sobolev
    {α : Type*} {ε : α → ℝ} {F : α → ℕ → Gas} {G f : α → Gas} {φ : α → ℕ → ℕ}
    {p η : ℝ} {D : Gas} (h : UniformPhaseLimit p ε F G φ f) (hp : 5 < p)
    (he : ∀ i, 0 < ε i)
    (hu : UniformWords p η (fun i : α × ℕ => ε i.1) (fun i => F i.1 i.2) D)
    (i : α) (a : ℝ) (ha : 0 ≤ a) :
    (∀ n, ∀ t ∈ Icc (0 : ℝ) 2,
      MemSobolev a (fun z => F i (φ i n) t z.1 z.2 - f i t z.1 z.2)) ∧
    TendstoUniformlyOn (fun n t =>
      phaseNorm a (fun z => F i (φ i n) t z.1 z.2 - f i t z.1 z.2)) (fun _ => 0)
      atTop (Icc (0 : ℝ) 2) := by
  apply (h.converges i).strong_sobolev hp ha
    (fun n => hu.smooth (i, φ i n)) (h.phase_smooth i)
  intro j
  obtain ⟨C, hC, hb⟩ := hu.phase (fun a => (he a.1).le) j
  refine ⟨C * ε i, mul_nonneg hC (he i).le, fun n t ht x v => ?_⟩
  rw [mul_assoc]
  exact hb (i, φ i n) t ht x v

end Boltzmann
