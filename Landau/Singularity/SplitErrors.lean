module

public import Landau.Singularity.Fine
public import Landau.Singularity.InitialCoefficient

/-!
# The velocity split in the matrix error estimate

Section 4.5. The velocity-dependent part of `eq:fine` is o(D²)
as the velocity radius tends to infinity. For any prescribed small
multiple of D², a time-independent bound on a compact ball covers
the remaining velocities. Thus the residual convolution costs at most
a constant times Λ⁵, which is negligible relative to H₂*.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

variable {n : ℕ} {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- Two powers of the shifted logarithm grow more slowly than D. -/
theorem tendsto_L_sq_div_D : Tendsto (fun r => L r ^ 2 / D r) atTop (𝓝 0) := by
  have h := (tendsto_L_div_log.pow 2).mul
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero
  rw [mul_zero] at h
  refine tendsto_zero_of_abs_le h ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have hp := zero_lt_one.trans hr
  have hl := log_pos hr
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (D_pos hp).le), rpow_two, rpow_one]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hp (le_D hp.le)).trans_eq (by field_simp)

/-- Both velocity-dependent errors in `eq:fine` are o(D²). -/
theorem tendsto_fineSpatialCost_div_D_sq :
    Tendsto (fun r => fineSpatialCost r / D r ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).add tendsto_L_sq_div_D
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hd := D_pos hr
  unfold fineSpatialCost
  field_simp

/-- Quantified velocity split, valid on all bracket radii. -/
theorem split_velocity {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 1 ≤ r → fineSpatialCost r ≤ δ * D r ^ 2 + A := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (tendsto_fineSpatialCost_div_D_sq.eventually (gt_mem_nhds hδ))
  let R' := max 1 R
  have hp : 0 < R' := zero_lt_one.trans_le (le_max_left _ _)
  have hd := D_pos hp
  refine ⟨D R' ^ 2 + D R' * L R' ^ 2, by positivity, fun r hr => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  have hdr := D_pos hr'
  rcases le_total r R' with h | h
  · have hd' := D_strictMonoOn.monotoneOn hr'.le hp.le h
    have hl' := L_strictMonoOn.monotoneOn hr'.le hp.le h
    refine (add_le_add ?_ (mul_le_mul hd' (pow_le_pow_left₀ (L_pos hr'.le).le hl' 2)
      (sq_nonneg _) hd.le)).trans (le_add_of_nonneg_left (by positivity))
    exact (mul_le_of_le_one_left (sq_nonneg _) (rpow_le_one_of_one_le_of_nonpos hr
      (by norm_num : -(1 / 2 : ℝ) ≤ 0))).trans (pow_le_pow_left₀ hdr.le hd' _)
  · exact ((div_lt_iff₀ (pow_pos hdr 2)).mp (hR r ((le_max_right 1 R).trans h))).le.trans
      (le_add_of_nonneg_right (by positivity))

/-- The time-dependent remainder of the split only costs Λ⁴. -/
theorem split_weight {s δ A : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hA : 0 ≤ A)
    (ha : ∀ r : ℝ, 1 ≤ r → fineSpatialCost r ≤ δ * D r ^ 2 + A) (v : Vel) :
    fineWeight s v ≤ δ * D (bracket v) ^ 2 + (A + 1) * Lambda s ^ 4 := by
  have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (Kernel.one_le_Lambda hs) (n := 4)) hA
  unfold fineWeight
  linarith only [h, ha _ (one_le_bracket v)]

/-- First place the small velocity factor in front of a fixed
convolution cost. The residual bound is uniform in time and location. -/
theorem split_mixed (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ q : Phase,
      |mixed I 1 (g t) q - mixed I 1 initial q| ≤
        P q.1 q.2 * (δ * D (bracket q.2) ^ 2 + A * Lambda (1 - t) ^ 4) := by
  let K := fineConst C n * ε
  have hk : 0 ≤ K := mul_nonneg (fineConst_nonneg hg n) hg.pos.le
  have hkp : 0 < K + 1 := by positivity
  obtain ⟨A, hA, ha⟩ := split_velocity (div_pos hδ hkp)
  refine ⟨K * (A + 1), by positivity, fun t ht q => ?_⟩
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have h₁ : K * (δ / (K + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hkp]
    linarith
  have h₂ := mul_le_mul_of_nonneg_left (split_weight hs hA ha q.2) hk
  refine (fine hg I hI ht q).trans ?_
  rw [mul_right_comm (fineConst C n * ε) (P q.1 q.2), mul_comm]
  apply mul_le_mul_of_nonneg_left _ (P_pos _ _).le
  exact h₂.trans (by linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (D (bracket q.2)))])

end Landau.Singularity
