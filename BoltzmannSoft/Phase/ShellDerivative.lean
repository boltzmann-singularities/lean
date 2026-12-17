module

public import BoltzmannSoft.Phase.ShellMass
public import BoltzmannSoft.Regularity.Physical
public import BoltzmannSoft.Regularity.Solution
public import BoltzmannSoft.Characteristics.Ball

/-!
# Derivative estimates on each velocity shell

For the dyadic argument of §2.4 in Theorem 1 (`theo:main`), use the
bounds after (2.8), `eq:product`, in physical coordinates. By the
product rule, the cutoffs preserve the estimates on every order of
the Fréchet derivative. The main result `localized_derivative` bounds
the j-th derivative of h_R by a multiple of B(R)D(R)ʲ, uniformly in
time and in the dyadic radius.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open BoltzmannSoft.Regular BoltzmannSoft.LineEstimate
open scoped ContDiff

namespace BoltzmannSoft.VelocityPartition

variable {k : Kernel} {d S t : ℝ} {f : Gas}

/-- The fixed point on the slab has the pre-focus regularity hypotheses. -/
theorem preFocus (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    PreFocus k d f :=
  preFocus_of_mild hf ((hf.continuousOn hd hs).mono (fun _ h => h.1))

/-- Returning to physical space is composition with the backward shear. -/
theorem physical_eq (f : Gas) (t : ℝ) :
    (fun z : Phase => f t z.1 z.2) = moving f t ∘ backward t := by
  ext z
  simp only [Function.comp_apply, moving, backward_apply, sub_add_cancel]

/-- Each physical slice is smooth before the focus. -/
theorem physical_smooth (hf : PreFocus k d f) (hT : S < 1) (ht : t ∈ Icc (0:ℝ) S) :
    ContDiff ℝ ∞ (fun z : Phase => f t z.1 z.2) := by
  rw [physical_eq]
  exact ((hf.moving_frechet_smooth hT).2 t ht).comp (backward t).contDiff

/-- The physical phase derivative has a Gaussian majorant centred on
the free characteristic. -/
theorem physical_derivative_gaussian (hf : PreFocus k d f) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => f t w.1 w.2) z‖ ≤
        C * (profile k z.2 * width k z.2 ^ j) * Real.exp (-(‖Y (backward t z)‖ ^ 2) / 4) := by
  obtain ⟨C,hC,h⟩ := hf.moving_derivative_gaussian hT j
  refine ⟨C * 2 ^ j,by positivity,fun t ht z => ?_⟩
  rw [physical_eq]
  have hc := (hf.moving_frechet_smooth hT).2 t ht
  refine (iteratedFDeriv_backward hc ⟨ht.1,ht.2.trans hT.le⟩ j z).trans ?_
  refine (mul_le_mul_of_nonneg_right (h t ht (backward t z)) (by positivity : (0:ℝ) ≤ 2^j)).trans_eq ?_
  rw [backward_apply]
  ring

/-- The physical phase derivative is bounded uniformly in space. -/
theorem physical_derivative (hf : PreFocus k d f) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => f t w.1 w.2) z‖ ≤
        C * (profile k z.2 * width k z.2 ^ j) := by
  obtain ⟨C,hC,h⟩ := physical_derivative_gaussian hf hT j
  refine ⟨C,hC,fun t ht z => (h t ht z).trans ?_⟩
  have hp := profile_pos k z.2
  have hw := radial_pos k (bracket_pos z.2)
  change 0 < width k z.2 at hw
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

/-- Every velocity-localised phase slice is smooth. -/
theorem localized_smooth (hf : PreFocus k d f) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) (n : ℕ) : ContDiff ℝ ∞ (localized f n t) :=
  ((piece_smooth n).comp contDiff_snd).mul (physical_smooth hf hT ht)

/-- The phase derivative of a velocity cutoff is bounded uniformly in the radius. -/
theorem cutoff_phase_derivative (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n (z : Phase),
      ‖iteratedFDeriv ℝ j (fun w : Phase => piece n w.2) z‖ ≤ A := by
  obtain ⟨C,hC,h⟩ := piece_derivative j
  let L := ContinuousLinearMap.snd ℝ Vel Vel
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun z => by
    simpa only [one_mul] using (show ‖L z‖ ≤ ‖z‖ from norm_snd_le z))
  refine ⟨C,hC,fun n z => ?_⟩
  change ‖iteratedFDeriv ℝ j (piece n ∘ L) z‖ ≤ C
  rw [L.iteratedFDeriv_comp_right (piece_smooth n) z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans ?_
  exact (h n _).trans (div_le_self hC (one_le_pow₀ (R_one n)))

/-- The two weights at the velocity and at the radius of its shell are
comparable with fixed constants. -/
theorem shell_weight (k : Kernel) {n : ℕ} {v : Vel} (hv : v ∈ shell n) {i j : ℕ} (hi : i ≤ j) :
    profile k v * width k v ^ i ≤
      (2 ^ degree k * (1 + Real.log 2) * 27 ^ j) *
      (scalarProfile k (R n) * radialWidth k (R n) ^ j) := by
  have hB := scalarProfile_dilate k (bracket_pos v) (R_pos n) (by norm_num : (1:ℝ) ≤ 2) hv.1
  have hD : width k v ≤ 27 * radialWidth k (R n) := by
    simpa only [show (3:ℝ)^3 = 27 by norm_num, show width k v = radialWidth k (bracket v) from rfl] using
      radial_scale k (by norm_num : (1:ℝ) ≤ 3) (bracket_pos v) (R_pos n) hv.2
  have hw : 1 ≤ width k v := radial_one k (one_le_bracket _)
  have ht := (pow_le_pow_right₀ hw hi).trans (pow_le_pow_left₀ (zero_le_one.trans hw) hD _)
  rw [mul_pow] at ht
  exact (mul_le_mul hB ht (pow_nonneg (zero_le_one.trans hw) _) ((profile_pos ..).le.trans hB)).trans_eq
    (by ring)

/-- Off the closed shell even the derivatives of the localised field vanish. -/
theorem localized_derivative_zero (f : Gas) (t : ℝ) (n j : ℕ) {z : Phase}
    (hz : z.2 ∉ shell n) : iteratedFDeriv ℝ j (localized f n t) z = 0 := by
  have hs : tsupport (localized f n t) ⊆ Prod.snd ⁻¹' shell n := by
    apply closure_minimal _ ((shell_closed n).preimage continuous_snd)
    intro w hw
    by_contra h
    exact hw (localized_zero f n t h)
  by_contra h
  exact hz (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) j h))

/-- The order-j derivative bound on h_R, with a constant common to all
dyadic radii and all times in the slab, including the Gaussian. -/
theorem localized_derivative_gaussian (hf : PreFocus k d f) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (localized f n t) z‖ ≤
        C * (scalarProfile k (R n) * radialWidth k (R n) ^ j) *
          Real.exp (-(‖Y (backward t z)‖ ^ 2) / 4) := by
  choose A hA ha using cutoff_phase_derivative
  choose B hB hb using physical_derivative_gaussian hf hT
  let K := 2 ^ degree k * (1 + Real.log 2) * 27 ^ j
  let C := fun i : ℕ => (j.choose i : ℝ) * A i * B (j-i) * K
  let M := ∑ i ∈ Finset.range (j+1), C i
  refine ⟨|M|+1, by positivity, fun n t ht z => ?_⟩
  let W := scalarProfile k (R n) * radialWidth k (R n) ^ j
  have hW : 0 ≤ W := mul_nonneg (scalarProfile_pos k (R_pos n)).le
    (pow_nonneg (radial_pos k (R_pos n)).le _)
  by_cases hz : z.2 ∈ shell n
  · have hu : ContDiff ℝ ∞ (fun w : Phase => piece n w.2) := (piece_smooth n).comp contDiff_snd
    refine (norm_iteratedFDeriv_mul_le hu (physical_smooth hf hT ht) z (by simp : (j : ℕ∞ω) ≤ ∞)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)) hW) (Real.exp_pos _).le)
    unfold M
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₁ := mul_le_mul_of_nonneg_left (ha i n z) (Nat.cast_nonneg (j.choose i))
    have h₂ := (hb (j-i) t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (shell_weight k hz (Nat.sub_le j i)) (hB _).le) (Real.exp_pos _).le)
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA _))).trans_eq ?_
    unfold C K
    ring
  · rw [localized_derivative_zero f t n j hz, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hW) (Real.exp_pos _).le

/-- Uniform spatial derivative estimate for each h_R, with the explicit
power of the shell width used in the integer Sobolev estimate. -/
theorem localized_derivative (hf : PreFocus k d f) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (localized f n t) z‖ ≤
        C * (scalarProfile k (R n) * radialWidth k (R n) ^ j) := by
  obtain ⟨C,hC,h⟩ := localized_derivative_gaussian hf hT j
  refine ⟨C,hC,fun n t ht z => (h n t ht z).trans ?_⟩
  have hp := scalarProfile_pos k (R_pos n)
  have hw := radial_pos k (R_pos n)
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

end BoltzmannSoft.VelocityPartition
