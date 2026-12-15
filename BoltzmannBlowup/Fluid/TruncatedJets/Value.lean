module

public import BoltzmannBlowup.Fluid.TruncatedJets.Weights
public import BoltzmannBlowup.Fluid.Moments.Background

/-!
# All spatial moments for the difference of exact solutions

§5.2, `eq:control`. First bound the initial difference uniformly in a capped
phase weight. Gronwall's inequality propagates this estimate without
retaining the cap in the constant. Removing it gives fast decay in both
phase variables through the entire closed time interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket bracket_le_norm)
open BoltzmannBlowup.Fluid.Gain
namespace BoltzmannBlowup.Fluid.TruncatedJets


variable {ε T U D A B c δ a : ℝ} {F H P : Gas} {k : ℕ}

private theorem compact_weight {f : Phase → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, ∀ x v, |f (x,v)| ≤ D * weight k R 0 x v := by
  let g := fun z : Phase => |f z| * max (bracket z.1) (bracket z.2) ^ k * bracket z.2 ^ 4
  have hg : Continuous g := by
    have h := bracket_contDiff.continuous
    unfold g
    fun_prop
  have hk : IsCompact (tsupport f) := hc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun R x v => ?_⟩
  by_cases hs : (x,v) ∈ tsupport f
  · have hp := zero_lt_one.trans_le (size_one R x v)
    have hv := bracket_pos v
    rw [weight, tail, ← mul_div_assoc, le_div_iff₀ (by positivity),
      le_mul_inv_iff₀ (by positivity)]
    have h : size R x v ≤ max (bracket x) (bracket v) :=
      max_le_max (min_le_right _ _) le_rfl
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h k) (abs_nonneg _))
      (pow_pos hv _).le).trans
      ((le_abs_self (g (x,v))).trans ((hC _ hs).trans (le_max_right _ _)))
  · rw [image_eq_zero_of_notMem_tsupport hs, abs_zero]
    exact mul_nonneg (le_max_left _ _) (weight_pos _ _ _ _ _).le

/-- Uniform in the spatial cap, the initial perturbation has all phase weights. -/
theorem initial_weight (h : Mild.Solution ε T U B F) (hp : Mild.Solution ε T U A P)
    (hu : 0 ≤ U) (hc : HasCompactSupport (Function.uncurry ((F-P) 0))) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, ∀ x v, |(F - P) 0 x v| ≤ D * weight k R 0 x v := by
  have he : Continuous (Function.uncurry ((F - P) 0)) :=
    (h.continuous.sub hp.continuous).comp_continuous
      (continuous_const.prodMk continuous_id)
      (fun _ => ⟨⟨le_rfl,hu⟩,mem_univ _⟩)
  exact compact_weight he hc k

private theorem capped_volterra {C E R : ℝ}
    (h : Mild.Solution ε T U B F) (hp : Mild.Solution ε T U A P) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * tail (k + 4) v)
    (hg : ∀ t ∈ Icc 0 U, ∀ x v, |P t x v| ≤ D * tail (k + 4) v)
    (hC : 0 ≤ C) (hc : Lip ε D C (tail 4)) (he : Lip ε D E (tail (k + 4)))
    (hR : 1 ≤ R) {L : ℝ} (hi : ∀ x v, |(F - P) 0 x v| ≤ L * weight k R 0 x v) :
    Mild.Volterra ε T U L (max C E) (weight k R) (F - P)
      (Mild.signed ε F - Mild.signed ε P) := by
  refine ⟨fun y v => (h.integrable y v).sub (hp.integrable y v), ?_, hi, ?_⟩
  · intro t ht y v
    simp only [Pi.sub_apply, Mild.signed]
    rw [h.mild t ht, hp.mild t ht,
      integral_sub ((h.integrable y v).mono_set (Icc_subset_Icc le_rfl ht.2))
        ((hp.integrable y v).mono_set (Icc_subset_Icc le_rfl ht.2))]
    ring
  · intro t ht x b hb hd v
    have hz := weight_lip hD hc he hR (h.weighted.joint.measurable ht.1 x)
      (hp.weighted.joint.measurable ht.1 x) (hf t ht.1 x) (hg t ht.1 x) hb hd v
    exact hz.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (mul_nonneg (hC.trans (le_max_left _ _)) hb) (timeWeight_one ht.2))
      (weight_pos _ _ _ _ _).le)

private theorem capped_finite {R : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * tail (k + 4) v)
    (hg : ∀ t ∈ Icc 0 U, ∀ x v, |P t x v| ≤ D * tail (k + 4) v) :
    ∃ N : ℝ, 0 ≤ N ∧ Mild.Control U (weight k R) (F - P) N := by
  have hr := zero_le_one.trans hR
  refine ⟨(D+D) * R^k, by positivity, fun t ht x v => ?_⟩
  exact (Mild.sub_control (hf t ht x) (hg t ht x) v).trans
    ((mul_le_mul_of_nonneg_left (finite_weight hR k t x v) (add_nonneg hD hD)).trans_eq
      (mul_assoc _ _ _).symm)

private theorem uncap {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (z : Phase)
    (hb : |F t z.1 z.2| ≤ L * weight k (bracket z.1) t z.1 z.2) :
    (1 + ‖z‖)^k * |F t z.1 z.2| ≤ 2^k * L := by
  have hh := size_one (bracket z.1) z.1 z.2
  have he : 1 + ‖z‖ ≤ 2 * size (bracket z.1) z.1 z.2 := by
    rw [two_mul, Prod.norm_def]
    refine add_le_add hh ?_
    rw [size,min_self]
    exact max_le_max (norm_le_bracket _) (norm_le_bracket _)
  have hs := zero_lt_one.trans_le hh
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) he k) hb
    (abs_nonneg _) (pow_pos (by positivity) k).le).trans ?_
  rw [mul_pow, weight, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hL (tail_le 4 z.2))
    (by positivity : 0 ≤ (2 : ℝ)^k * size (bracket z.1) z.1 z.2 ^ k)).trans_eq (by ring)

/-- Propagation of any given capped bound on the initial difference,
with the stronger velocity power used to remove the cap. -/
theorem difference_decay_of_weight (hε : 0 < ε) (hT : 0 ≤ T) (hu : 0 ≤ U)
    (h : Mild.Solution ε T U B F) (hp : Mild.Solution ε T U A P)
    (hw : ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, ∀ x v, |(F - P) 0 x v| ≤ L * weight k R 0 x v)
    (hD : 0 ≤ D)
    (hf : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * tail (k + 4) v)
    (hg : ∀ t ∈ Icc 0 U, ∀ x v, |P t x v| ≤ D * tail (k + 4) v) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase, (1 + ‖z‖)^k * |(F - P) t z.1 z.2| ≤ N := by
  obtain ⟨L,hL,hi⟩ := hw
  obtain ⟨C,hC,h₁⟩ := polynomial_lip ε hD (show 3 < (4 : ℕ) by norm_num)
  obtain ⟨E,hE,h₂⟩ := polynomial_lip ε hD (show 3 < k + 4 by omega)
  let W := (2 + U/ε)^k
  let N := 2 * (W * L) * Mild.clock T (2 * (max C E * W)) U
  have hN : 0 ≤ N := by
    have hz := Mild.clock_pos T (2 * (max C E * W)) U
    have hw : 0 < W := by unfold W; positivity
    unfold N
    positivity
  refine ⟨2^k*N, by positivity, fun t ht z => uncap hN t z ?_⟩
  have hz := bracket_one z.1
  exact Mild.volterra_bound hT (hC.le.trans (le_max_left _ _)) hL
    (weight_flight hε hu k (bracket z.1))
    (capped_volterra h hp hD hf hg hC.le h₁ h₂ hz (hi _))
    (capped_finite hz hD hf hg) t ht z.1 z.2

/-- Rapid phase decay of the difference at order zero, assuming a compact
initial difference and one stronger integrable velocity weight. -/
theorem difference_decay (hε : 0 < ε) (hT : 0 ≤ T) (hu : 0 ≤ U)
    (h : Mild.Solution ε T U B F) (hp : Mild.Solution ε T U A P)
    (hc : HasCompactSupport (Function.uncurry ((F-P) 0))) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * tail (k + 4) v)
    (hg : ∀ t ∈ Icc 0 U, ∀ x v, |P t x v| ≤ D * tail (k + 4) v) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase, (1 + ‖z‖)^k * |(F - P) t z.1 z.2| ≤ N :=
  difference_decay_of_weight hε hT hu h hp (initial_weight h hp hu hc k) hD hf hg

/-- Polynomial phase decay relative to a regular background from the
two initial and propagated weighted estimates. -/
theorem finite_value_of_weight {G : ℝ → Gas}
    (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hf : Mild.Solution ε T U B F) (k : ℕ)
    (hw : ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, ∀ x v, |(F - G a) 0 x v| ≤ L * weight k R 0 x v)
    (hv : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      |F t x v| ≤ C * bracket v ^ (-(↑(k+4 : ℕ) : ℝ))) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
      (1 + ‖z‖)^k * |(F - G a) t z.1 z.2| ≤ N := by
  obtain ⟨A,_,hs⟩ := Moments.regular_solution hε hT.le hU le_rfl hg
  obtain ⟨C,hC,h₁⟩ := hv
  obtain ⟨E,hE,h₂⟩ := hg.velocity 0 (k+4)
  refine difference_decay_of_weight hε hT.le (hT.le.trans hTU) hf (hs a ha) hw
    (add_nonneg hC.le hE) ?_ ?_
  · intro t ht x v
    rw [tail_eq]
    exact (h₁ t ht x v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE)
      (Real.rpow_nonneg (bracket_pos _).le _))
  · intro t ht x v
    have he := h₂ a ha t ht (x,v)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at he
    rw [tail, le_mul_inv_iff₀ (pow_pos (bracket_pos _) _), mul_comm]
    exact he.trans (le_add_of_nonneg_left hC.le)

/-- For each finite cut the perturbation of the regular gas decays with all
phase weights, including at the designated focusing time. -/
theorem finite_value {G : ℝ → Gas} {bounded : Bool}
    (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε) (hB : 0 < B)
    (hh : Pulse.Bounds ε T δ bounded H) (hc : HasCompactSupport (Function.uncurry (H 0)))
    (hf : Mild.Perturbation ε T U B c δ bounded (G a) H F) (k : ℕ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
      (1 + ‖z‖)^k * |(F - G a) t z.1 z.2| ≤ N := by
  refine finite_value_of_weight hε hT hTU hU hg ha hf.toSolution k ?_
    (Mild.finite_power hε hT hTU hU hg ha hB hh hc hf (k+4))
  change ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, ∀ x v,
    |Function.uncurry ((F - G a) 0) (x,v)| ≤ L * weight k R 0 x v
  have hi : Function.uncurry ((F - G a) 0) =
      fun z : Phase => Real.exp (T / ε ^ 2) * Function.uncurry (H 0) z := by
    ext z
    simp only [Function.uncurry,Pi.sub_apply,hf.initial,add_sub_cancel_left]
  rw [hi]
  exact compact_weight (continuous_const.mul (hh.smooth 0).continuous) hc.mul_left k

end BoltzmannBlowup.Fluid.TruncatedJets
