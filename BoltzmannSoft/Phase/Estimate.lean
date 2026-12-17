module

public import BoltzmannSoft.Phase.Pairing
public import BoltzmannSoft.Phase.Summation

/-!
# The critical weighted estimate for a phase slice

Theorem 1, `theo:main`, §2.4. A direct bound and a tenth-order
mean value estimate give `DerivativeControl.paired_point` with the smaller
of two factors. Summing the resulting dyadic energies and using the
cancellation at s* trades the weighted derivatives for a single power
of the density times V² in `DerivativeControl.dyadic_energy`.
The estimate also holds for differences of two phase slices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Metric BoltzmannSoft.Regular
open scoped ContDiff

namespace BoltzmannSoft.PhaseDifference

/-- The two pre-focus derivative estimates needed by the dyadic argument. -/
structure DerivativeControl (k : Kernel) (M : ℝ) (F : Phase → ℝ) : Prop where
  /-- The common upper bound is nonnegative. -/
  nonneg : 0 ≤ M
  /-- Smoothness on the entire phase space. -/
  smooth : ContDiff ℝ ∞ F
  /-- Zeroth-order estimate, used for large mesh sizes. -/
  value : ∀ z, |F z| ≤ M * profile k z.2
  /-- Tenth-order estimate, used for small mesh sizes. -/
  derivative : ∀ z, ‖iteratedFDeriv ℝ 10 F z‖ ≤ M * (profile k z.2 * width k z.2 ^ 10)

variable {k : Kernel} {M : ℝ} {F G : Phase → ℝ}

/-- Differences have the same type of estimates, with a doubled constant. -/
theorem DerivativeControl.sub (hF : DerivativeControl k M F) (hG : DerivativeControl k M G) :
    DerivativeControl k (M + M) (F - G) where
  nonneg := add_nonneg hF.nonneg hF.nonneg
  smooth := hF.smooth.sub hG.smooth
  value z := by
    rw [Pi.sub_apply, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hF.value z) (hG.value z))
  derivative z := by
    rw [iteratedFDeriv_sub (hF.smooth.of_le (by simp)) (hG.smooth.of_le (by simp)),
      Pi.sub_apply, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hF.derivative z) (hG.derivative z))

private theorem nearby (k : Kernel) (z a : Phase) (ha : ‖a‖ ≤ 10) :
    profile k (z+a).2 ≤ 12 ^ 5 * profile k z.2 ∧
    width k (z+a).2 ≤ 12 ^ 3 * width k z.2 := by
  obtain ⟨hu,hv⟩ := bracket_shift (v := z.2) ((norm_snd_le a).trans ha)
  rw [show (2:ℝ) + 10 = 12 by norm_num] at hu hv
  exact ⟨profile_scale k (by norm_num) hv,
    radial_scale k (by norm_num) (bracket_pos _) (bracket_pos _) hu⟩

/-- The constant accounting for bounded translations in a paired difference. -/
def pairedConstant (M : ℝ) : ℝ := 2 ^ 10 * (M * 12 ^ 5) + M * (12 ^ 5 * (12 ^ 3) ^ 10)

/-- Nonnegativity of the constant in the paired estimate. -/
theorem pairedConstant_nonneg (hM : 0 ≤ M) : 0 ≤ pairedConstant M := by
  unfold pairedConstant
  positivity

private theorem step_bound (n : ℕ) {e : Phase} (he : ‖e‖ ≤ 1) :
    ‖step n • e‖ ≤ 1 / (2 : ℝ) ^ n ∧ ‖step n • e‖ ≤ 1 := by
  have hp : 0 < step n := by unfold step; positivity
  have h : ‖step n • e‖ ≤ 1 / (2 : ℝ) ^ n := by
    rw [norm_smul, Real.norm_of_nonneg hp.le]
    refine (mul_le_of_le_one_right hp.le he).trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  exact ⟨h,h.trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num)) |>.trans
    (by norm_num))⟩

/-- The paired increment for a dyadic translation is bounded by its
large-mesh estimate times the dimensionless crossover cost. -/
theorem DerivativeControl.paired_point (hF : DerivativeControl k M F) {e : Phase}
    (he : ‖e‖ ≤ 1) (n : ℕ) (z : Phase) :
    |diff F (pairedSteps (step n • e)) z| ≤
      pairedConstant M * profile k z.2 * cost (width k z.2) n := by
  let a := step n • e
  let l := pairedSteps a
  have hM := hF.nonneg
  have hp := profile_pos k z.2
  have hw := width_pos k z.2
  have hlen : l.length = 10 := by simp [l, pairedSteps]
  have hs : Small l := by
    intro h hh
    rcases List.mem_append.mp hh with hh | hh
    · rw [List.eq_of_mem_replicate hh, norm_neg]
      exact (step_bound n he).2
    · rw [List.eq_of_mem_replicate hh]
      exact (step_bound n he).2
  rw [cost, mul_min_of_nonneg _ _ (mul_nonneg (pairedConstant_nonneg hM) hp.le), mul_one]
  refine le_min ?_ ?_
  · have hb : |diff F l z| ≤ 2 ^ l.length * (M * (12 ^ 5 * profile k z.2)) := by
      apply diff_gross F l hs z
      intro b hb
      rw [hlen, Nat.cast_ofNat] at hb
      exact (hF.value _).trans (mul_le_mul_of_nonneg_left (nearby k z b hb).1 hM)
    rw [hlen] at hb
    refine hb.trans ?_
    unfold pairedConstant
    exact (le_of_eq (by ring : 2 ^ 10 * (M * (12 ^ 5 * profile k z.2)) =
      2 ^ 10 * (M * 12 ^ 5) * profile k z.2)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le)
  · let C := M * (12 ^ 5 * (12 ^ 3) ^ 10)
    have hC : 0 ≤ C := by unfold C; positivity
    have hbd (w : Phase) (h : w ∈ closedBall z (l.length : ℝ)) :
        ‖iteratedFDeriv ℝ (0 + l.length) F w‖ ≤ C * (profile k z.2 * width k z.2 ^ 10) := by
      rw [hlen, zero_add]
      rw [mem_closedBall, dist_eq_norm, hlen, Nat.cast_ofNat] at h
      obtain ⟨hb,hD⟩ := nearby k z (w-z) h
      rw [show z + (w - z) = w by abel] at hb hD
      refine (hF.derivative w).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hb (pow_le_pow_left₀ (width_pos k w.2).le hD 10)
          (by positivity) (by positivity)) hM).trans_eq ?_
      unfold C
      ring
    have hb := mixed_mvt hF.smooth l hs z 0 hbd
    have hprod : (l.map norm).prod = ‖a‖ ^ 10 := by
      rw [show l = List.replicate 5 (-a) ++ List.replicate 5 a from rfl, List.map_append,
        List.map_replicate, List.map_replicate, List.prod_append, List.prod_replicate,
        List.prod_replicate, norm_neg, ← pow_add]
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hprod] at hb
    refine hb.trans ?_
    have hCs : C ≤ pairedConstant M := le_add_of_nonneg_left (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hCs (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) (step_bound n he).1 10)
      (by positivity) (mul_nonneg (pairedConstant_nonneg hM) (by positivity))).trans_eq ?_
    rw [div_pow, div_pow, one_pow]
    ring

/-- Absolute phase density with the energy weight. -/
def weightedMass (F : Phase → ℝ) (z : Phase) : ℝ := |F z| * bracket z.2 ^ 2

/-- Nonnegativity of the weighted integrand. -/
theorem weightedMass_nonneg (F : Phase → ℝ) (z : Phase) : 0 ≤ weightedMass F z :=
  mul_nonneg (abs_nonneg _) (sq_nonneg _)

/-- An absolute weighted integral bounds both the L¹ and L² quantities
used by Plancherel, uniformly in the density. -/
theorem DerivativeControl.mass (hF : DerivativeControl k M F)
    (hi : Integrable (weightedMass F) (volume.prod volume)) :
    Integrable F (volume.prod volume) ∧ MemLp F 2 (volume.prod volume) ∧
    (∫ z, ‖F z‖ ^ 2 ∂volume.prod volume) ≤ M * (∫ z, weightedMass F z ∂volume.prod volume) := by
  have hm := hF.smooth.continuous.measurable
  have hb (z : Phase) : ‖F z‖ ≤ weightedMass F z := by
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (one_le_bracket _))
  have hq (z : Phase) : ‖F z‖ ^ 2 ≤ M * weightedMass F z := by
    rw [sq]
    have h₁ : ‖F z‖ ≤ M := by
      rw [Real.norm_eq_abs]
      exact (hF.value z).trans (mul_le_of_le_one_right hF.nonneg (profile_le_one ..))
    exact mul_le_mul h₁ (hb z) (norm_nonneg _) hF.nonneg
  have hmeas : Measurable (fun z => ‖F z‖ ^ 2) := by fun_prop
  have h₂ := (hi.const_mul M).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hq z)
  refine ⟨hi.mono' hm.aestronglyMeasurable (ae_of_all _ hb),
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr h₂, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono h₂ (hi.const_mul M) hq

private theorem paired_sum (hF : DerivativeControl k M F) {e : Phase} (he : ‖e‖ ≤ 1)
    (N : ℕ) (z : Phase) :
    (∑ n ∈ Finset.range N, scale (sobolevIndex k) n *
      (F z * diff F (pairedSteps (step n • e)) z)) ≤
      4 * pairedConstant M * weightedMass F z := by
  let P := pairedConstant M * profile k z.2
  let D := width k z.2
  have hp := pairedConstant_nonneg hF.nonneg
  have hP : 0 ≤ P := mul_nonneg hp (profile_pos ..).le
  have hb (n : ℕ) : scale (sobolevIndex k) n *
      (F z * diff F (pairedSteps (step n • e)) z) ≤
      (|F z| * P) * (scale (sobolevIndex k) n * cost D n) := by
    rw [mul_left_comm (|F z| * P), mul_assoc |F z|]
    refine mul_le_mul_of_nonneg_left ?_ (scale_pos ..).le
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hF.paired_point he n z) (abs_nonneg _)
  refine (Finset.sum_le_sum (fun n _ => hb n)).trans ?_
  rw [← Finset.mul_sum]
  have hs := sobolev_index_bounds k
  have h := scale_sum (s := sobolevIndex k) (width_ge_one k z.2)
    (by linarith only [hs.1]) (by linarith only [hs.2]) N
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) hP)).trans ?_
  have hcrit := mul_le_mul_of_nonneg_left (critical_weight k z.2)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp) (abs_nonneg (F z)))
  unfold weightedMass P
  linarith only [hcrit]

/-- Weighted dyadic energy estimate in every phase direction with bounded norm.
The constant is independent of the number of dyadic frequencies. -/
theorem DerivativeControl.dyadic_energy (hF : DerivativeControl k M F)
    (hi : Integrable (weightedMass F) (volume.prod volume)) (e : EuclideanPhase)
    (he : ‖e‖ ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, scale (sobolevIndex k) n *
      ∫ z : EuclideanPhase, ‖increment (fun x => (F x.ofLp : ℂ)) (step n • e) 5 z‖ ^ 2) ≤
      4 * pairedConstant M * (∫ z, weightedMass F z ∂volume.prod volume) := by
  have he' : ‖e.ofLp‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le ((WithLp.norm_fst_le Vel e).trans he) ((WithLp.norm_snd_le Vel e).trans he)
  have h₂ := (hF.mass hi).2.1
  let g := fun n z => scale (sobolevIndex k) n *
      (F z * diff F (pairedSteps (step n • e.ofLp)) z)
  have hg (n : ℕ) : Integrable (g n) (volume.prod volume) :=
    (h₂.integrable_mul (diff_memLp h₂ _)).const_mul _
  have heq (n : ℕ) :
      scale (sobolevIndex k) n *
        (∫ z : EuclideanPhase, ‖increment (fun x => (F x.ofLp : ℂ)) (step n • e) 5 z‖ ^ 2) =
      ∫ z, g n z ∂volume.prod volume := by
    rw [paired_energy h₂, ← integral_const_mul]
  simp_rw [heq]
  rw [← integral_finsetSum _ (fun n _ => hg n), ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun n _ => hg n))
    (hi.const_mul _) (paired_sum hF he' N)

end BoltzmannSoft.PhaseDifference
