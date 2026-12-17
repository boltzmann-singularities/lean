module

public import Landau.Construction.Cutoff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth truncation of the Coulomb kernel

In §2 (`eq:coeff`) we write b = η⁻¹. Far from the origin one derivative
of the cut kernel costs at most a factor b, leaving a factor |u|⁻¹. We
prove this for arbitrary orders by differentiating the homogeneity
identity off the support of the bump, controlling the remaining compact
set by continuity, and rescaling once.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Landau.Coefficient

/-- Kernel derivatives of order l ≤ k are bounded by A bˡ / |u|. -/
structure DerivativeControl (k : ℕ) (b A : ℝ) (F : Vel → ℝ) : Prop where
  /-- The kernel used in integration by parts has no remaining singularity. -/
  smooth : ContDiff ℝ ∞ F
  /-- The order-dependent uniform bounds, in operator norm. -/
  estimate : ∀ ⦃l : ℕ⦄, l ≤ k → ∀ u : Vel,
    ‖iteratedFDeriv ℝ l F u‖ ≤ A * b ^ l * ‖u‖⁻¹

namespace DerivativeControl

variable {k : ℕ} {b A : ℝ} {F : Vel → ℝ}

/-- The zeroth order estimate in absolute values. -/
theorem abs_le (hF : DerivativeControl k b A F) (u : Vel) : |F u| ≤ A * ‖u‖⁻¹ := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] using
    hF.estimate (Nat.zero_le k) u

/-- One fewer derivative is also controlled. -/
theorem lower (hF : DerivativeControl (k + 1) b A F) : DerivativeControl k b A F :=
  ⟨hF.smooth, fun _ hl => hF.estimate (hl.trans k.le_succ)⟩

/-- Differentiating along a unit basis vector spends one factor b. -/
theorem step (hF : DerivativeControl (k + 1) b A F) (i : Fin 3) :
    DerivativeControl k b (A * b) (fun u => fderiv ℝ F u (basisVec i)) := by
  have hd := hF.smooth.fderiv_right (m := ∞) (by simp)
  refine ⟨hd.clm_apply contDiff_const, ?_⟩
  intro l hl u
  refine (norm_iteratedFDeriv_clm_apply_const hd.contDiffAt (by simp)).trans ?_
  rw [norm_basisVec, one_mul, norm_iteratedFDeriv_fderiv]
  exact (hF.estimate (Nat.succ_le_succ hl) u).trans_eq (by rw [pow_succ]; ring)

end DerivativeControl

/-- One entry of the Coulomb kernel outside a smooth unit cut-off. -/
def unitFar (i j : Fin 3) (u : Vel) : ℝ :=
  (1 - unitBump (E := Vel) u) * K u i j

/-- Smoothness of each entry of K away from zero. -/
theorem K_smoothAt {u : Vel} (hu : u ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun v => K v i j) u := by
  have hn : ContDiffAt ℝ ∞ (fun v : Vel => ‖v‖) u := contDiffAt_id.norm ℝ hu
  have hp (l : Fin 3) : ContDiffAt ℝ ∞ (fun v : Vel => v l) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contDiffAt
  have hz := norm_ne_zero_iff.mpr hu
  exact (hn.inv hz).mul
    (contDiffAt_const.sub (((hp i).mul (hp j)).div (hn.pow 2) (pow_ne_zero _ hz)))

/-- The far kernel vanishes identically near zero. -/
theorem unitFar_zero (i j : Fin 3) : unitFar i j =ᶠ[𝓝 0] 0 := by
  filter_upwards [(unitBump (E := Vel)).eventuallyEq_one] with u hu
  change unitBump (E := Vel) u = 1 at hu
  simp [unitFar, hu]

/-- The singularity has been removed on the far kernel. -/
theorem unitFar_smooth (i j : Fin 3) : ContDiff ℝ ∞ (unitFar i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (unitFar_zero i j)
  · exact (contDiffAt_const.sub (unitBump (E := Vel)).contDiff.contDiffAt).mul (K_smoothAt hu i j)

/-- The far kernel agrees with the original kernel outside the doubled ball. -/
theorem unitFar_eq {u : Vel} (hu : 2 ≤ ‖u‖) (i j : Fin 3) : unitFar i j u = K u i j := by
  have h := (unitBump (E := Vel)).zero_of_le_dist (x := u)
    (by simpa only [dist_zero_right, unitBump] using hu)
  simp [unitFar, h]

/-- Homogeneity holds on an open neighbourhood whenever both radii exceed two. -/
theorem unitFar_homogeneous {u : Vel} {t : ℝ} (ht : 0 < t)
    (hu : 2 < ‖u‖) (htu : 2 < ‖t • u‖) (i j : Fin 3) :
    (fun z => unitFar i j (t • z)) =ᶠ[𝓝 u] t⁻¹ • unitFar i j := by
  have h₁ : ∀ᶠ z in 𝓝 u, 2 < ‖z‖ := continuous_norm.continuousAt (Ioi_mem_nhds hu)
  have hnorm : Continuous (fun z : Vel => ‖t • z‖) := by fun_prop
  have h₂ : ∀ᶠ z in 𝓝 u, 2 < ‖t • z‖ := hnorm.continuousAt (Ioi_mem_nhds htu)
  filter_upwards [h₁, h₂] with z hz hz'
  change unitFar i j (t • z) = t⁻¹ * unitFar i j z
  rw [unitFar_eq hz'.le, unitFar_eq hz.le, K_smul ht, Matrix.smul_apply, smul_eq_mul]

/-- Differentiated homogeneity for the far kernel, again away from the bump. -/
theorem unitFar_scale_deriv {u : Vel} {t : ℝ} (ht : 0 < t)
    (hu : 2 < ‖u‖) (htu : 2 < ‖t • u‖) (i j : Fin 3) (l : ℕ) :
    t ^ l * ‖iteratedFDeriv ℝ l (unitFar i j) (t • u)‖ =
      t⁻¹ * ‖iteratedFDeriv ℝ l (unitFar i j) u‖ := by
  have he := ((unitFar_homogeneous ht hu htu i j).iteratedFDeriv ℝ l).eq_of_nhds
  have hd : ContDiff ℝ l (unitFar i j) := (unitFar_smooth i j).of_le (by simp)
  rw [iteratedFDeriv_comp_const_smul t hd,
    iteratedFDeriv_const_smul_apply hd.contDiffAt] at he
  simpa only [norm_smul, norm_pow, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] using congrArg norm he

private theorem unitFar_bound_aux (i j : Fin 3) (l : ℕ) :
    ∃ A : ℝ, ∀ u : Vel, ‖iteratedFDeriv ℝ l (unitFar i j) u‖ ≤ A * ‖u‖⁻¹ := by
  have hc := (unitFar_smooth i j).continuous_iteratedFDeriv (m := l) (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vel) 3).exists_bound_of_continuousOn hc.continuousOn
  have hpos : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨3 * C, ?_⟩
  intro u
  by_cases hu : u = 0
  · subst u
    rw [((unitFar_zero i j).iteratedFDeriv ℝ l).eq_of_nhds]
    simp
  have hnorm := norm_pos_iff.mpr hu
  rcases le_or_gt ‖u‖ 3 with h | h
  · have ha := hC u (by simpa only [Metric.mem_closedBall, dist_zero_right] using h)
    refine ha.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hnorm]
    exact (mul_le_mul_of_nonneg_left h hpos).trans_eq (mul_comm _ _)
  · let t := 3 / ‖u‖
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 := (div_le_one hnorm).mpr h.le
    have hn : ‖t • u‖ = 3 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact div_mul_cancel₀ _ hnorm.ne'
    have ha := hC (t • u) (by simp [Metric.mem_closedBall, hn])
    have he := unitFar_scale_deriv ht (by linarith : 2 < ‖u‖) (by rw [hn]; norm_num) i j l
    have hl := (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.le ht' (n := l))).trans ha
    rw [he, inv_mul_le_iff₀ ht] at hl
    exact hl.trans_eq (by unfold t; ring)

/-- Far kernels with an arbitrary positive inverse radius b. -/
def far (b : ℝ) (i j : Fin 3) (u : Vel) : ℝ := b * unitFar i j (b • u)

/-- The factor b restores the original Coulomb homogeneity. -/
theorem far_eq {b : ℝ} (hb : 0 < b) (i j : Fin 3) (u : Vel) :
    far b i j u = (1 - unitBump (E := Vel) (b • u)) * K u i j := by
  rw [far, unitFar, K_smul hb, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- A common derivative bound, uniform in all entries and all positive radii. -/
theorem far_control (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ b : ℝ, 0 < b → ∀ i j : Fin 3, DerivativeControl k b A (far b i j) := by
  choose C hC using unitFar_bound_aux
  obtain ⟨A, hA⟩ := Finite.exists_le (fun z : Fin 3 × Fin 3 × Fin (k + 1) =>
    C z.1 z.2.1 z.2.2)
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro b hb i j
  have hc : ContDiff ℝ ∞ (fun u : Vel => unitFar i j (b • u)) :=
    (unitFar_smooth i j).comp (show ContDiff ℝ ∞ (fun u : Vel => b • u) by fun_prop)
  refine ⟨contDiff_const.mul hc, ?_⟩
  intro l hl u
  have hd : ContDiff ℝ l (unitFar i j) := (unitFar_smooth i j).of_le (by simp)
  have h₁ : C i j l ≤ max 1 A :=
    (hA (i, j, ⟨l, Nat.lt_succ_of_le hl⟩)).trans (le_max_right _ _)
  change ‖iteratedFDeriv ℝ l (b • (fun u : Vel => unitFar i j (b • u))) u‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hc.contDiffAt.of_le (by simp)),
    iteratedFDeriv_comp_const_smul b hd, norm_smul, norm_smul, norm_pow,
    Real.norm_of_nonneg hb.le]
  have he := (hC i j l (b • u)).trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  rw [norm_smul, Real.norm_of_nonneg hb.le, mul_inv] at he
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (pow_nonneg hb.le l)) hb.le).trans_eq (by field_simp)

end Landau.Coefficient
