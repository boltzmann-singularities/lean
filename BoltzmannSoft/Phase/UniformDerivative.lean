module

public import BoltzmannSoft.Phase.ShellGaussian
public import BoltzmannSoft.Signed.Physical
public import BoltzmannSoft.Signed.Coordinate

/-!
# Uniformity of the derivative constants over the angular laws

The convention of §1.2 in Theorem 1 (`theo:main`) permits dependence
on γ and T. In §2.4 after (2.8), `eq:product`, there is also dependence
on the slab endpoint S and the derivative order j. Here
`physical_derivative_uniform` uses the signed iteration to obtain
one constant for every permitted amplitude and angular law.
`field_derivatives_uniform` keeps this uniformity through velocity
localisation and passage to Euclidean coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open BoltzmannSoft.Regular BoltzmannSoft.LineEstimate
open scoped ContDiff

namespace BoltzmannSoft.VelocityPartition

variable {S : ℝ}

/-- Absorbing the displacement part of the width in the Gaussian
has a cost depending on the order alone. -/
theorem paperWeight_velocity (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Kernel) (t : ℝ) (z : Phase),
      paperWeight k j t z.1 z.2 ≤ C * (profile k z.2 * width k z.2 ^ j) := by
  obtain ⟨C,hC,h⟩ := poly_exp (3*j) (by norm_num : 0 < (1:ℝ)/2)
  refine ⟨C,hC,fun k t z => ?_⟩
  let w : Phase := (z.1 - t • z.2,z.2)
  have hp := profile_pos k w.2
  have hw : 0 < width k w.2 := radial_pos k (bracket_pos w.2)
  have hd := pow_le_pow_left₀ (radial_pos k (paperRadius_pos w)).le (radial_le_width k w) j
  rw [mul_pow,← pow_mul] at hd
  have he : (1 + ‖Y w‖) ^ (3*j) * Real.exp (-(1/2:ℝ) * ‖Y w‖ ^ 2) ≤ C := by
    refine (mul_le_mul_of_nonneg_right (h _ (norm_nonneg _)) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]
  change Z k j (1/2) w ≤ C * (profile k w.2 * width k w.2 ^ j)
  unfold Z orderWeight
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hp.le)
    (Real.exp_pos _).le).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ profile k w.2 * width k w.2 ^ j))

/-- Operator-norm estimate for all physical derivatives with a common
constant over all angular laws at fixed γ,T and over all small amplitudes. -/
theorem physical_derivative_uniform (k₀ : Kernel) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ t ∈ Icc 0 S, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => f t w.1 w.2) z‖ ≤
        C * (profile k z.2 * width k z.2 ^ j) := by
  obtain ⟨A,hA,ha⟩ := phase_bound_uniform k₀ hT j
  obtain ⟨B,hB,hb⟩ := paperWeight_velocity j
  refine ⟨A*B,by positivity,fun k hg hL d hd hs f hf t ht z => ?_⟩
  have hw : 0 < width k z.2 := radial_pos k (bracket_pos _)
  have hp := profile_pos k z.2
  have hc := physical_smooth (preFocus hf hd hs) hT ht
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [Real.norm_eq_abs, iteratedFDeriv_mixed hc]
  have h := ha k hg hL d hd hs f hf t ht (List.ofFn u) List.length_ofFn z
  rw [List.map_ofFn,List.prod_ofFn] at h
  simp only [Function.comp_apply] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hb k t z) (by positivity)).trans_eq (by ring))

/-- Velocity localisation preserves uniformity of the derivative
constant. The weight on the right is evaluated at the dyadic radius. -/
theorem localized_derivative_uniform (k₀ : Kernel) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ n : ℕ, ∀ t ∈ Icc 0 S, ∀ z,
      ‖iteratedFDeriv ℝ j (localized f n t) z‖ ≤
        C * (scalarProfile k (R n) * radialWidth k (R n) ^ j) := by
  choose A hA ha using cutoff_phase_derivative
  choose B hB hb using physical_derivative_uniform k₀ hT
  let L := 2 ^ degree k₀ * (1 + Real.log 2) * 27 ^ j
  let M := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A i * B (j-i) * L
  refine ⟨|M|+1,by positivity,fun k hg hL d hd hs f hf n t ht z => ?_⟩
  have hw : 0 ≤ scalarProfile k (R n) * radialWidth k (R n) ^ j :=
    mul_nonneg (scalarProfile_pos _ (R_pos n)).le (pow_nonneg (radial_pos _ (R_pos n)).le _)
  by_cases hz : z.2 ∈ shell n
  · have hu : ContDiff ℝ ∞ (fun w : Phase => piece n w.2) := (piece_smooth n).comp contDiff_snd
    have hph := physical_smooth (preFocus hf hd hs) hT ht
    refine (norm_iteratedFDeriv_mul_le hu hph z (by simp : (j : ℕ∞ω) ≤ ∞)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)) hw)
    unfold M
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₁ := mul_le_mul_of_nonneg_left (ha i n z) (Nat.cast_nonneg (j.choose i))
    have h₂ := (hb (j-i) k hg hL d hd hs f hf t ht z).trans (mul_le_mul_of_nonneg_left
      (shell_weight k hz (Nat.sub_le j i)) (hB _))
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA _))).trans_eq ?_
    have he : degree k = degree k₀ := by rw [degree,degree,hg]
    rw [he]
    unfold L
    ring
  · rw [localized_derivative_zero f t n j hz, norm_zero]
    exact mul_nonneg (by positivity) hw

/-- All Euclidean derivative orders through j are controlled by a
single constant independent of d,f,b and R. -/
theorem field_derivatives_uniform (k₀ : Kernel) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ n : ℕ, ∀ t ∈ Icc 0 S, ∀ z, ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (field f n t) z‖ ≤
        C * (scalarProfile k (R n) * radialWidth k (R n) ^ j) := by
  choose B hB hb using localized_derivative_uniform k₀ hT
  let M := ∑ i ∈ Finset.range (j+1), B i
  refine ⟨|M|+1,by positivity,fun k hg hL d hd hs f hf n t ht z i hi => ?_⟩
  have hC : B i ≤ |M|+1 := by
    have h : B i ≤ M := Finset.single_le_sum (f := B) (fun i _ => (hB i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
    exact (h.trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)
  have hp := scalarProfile_pos k (R_pos n)
  have hw := radial_pos k (R_pos n)
  have hx := field_derivative_le (preFocus hf hd hs) hT ht n i z
  exact (hx.trans (hb i k hg hL d hd hs f hf n t ht _)).trans
    (mul_le_mul hC (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (radial_one k (R_one n)) hi)
      hp.le) (by positivity) (by positivity))

end BoltzmannSoft.VelocityPartition
