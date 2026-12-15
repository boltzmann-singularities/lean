module

public import BoltzmannBlowup.Torus.Regularity.CarlemanTail

/-!
# Smoothness of one dyadic piece of the distant gain difference (§3.2, `eq:dergain`)

The piece `f_k(z) = ∫_{carlemanPiece k} carlemanPhi … z ω dω` is `C⁸` in the phase point
and may be differentiated under the integral sign.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- On a dyadic piece the bound function is dominated by a constant times the
indicator of a ball in `ω`. -/
private theorem carlemanPiece_bnd_le {S : ℝ} (hS : S < 1) {r₁ lam0 : ℝ} (hr₁ : 0 ≤ r₁)
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ (n : ℕ) (z : Vel × Vel) (ω : Vel × carlemanE0),
      ω ∈ carlemanPiece k → carlemanBnd t n r₁ lam0 z ω ≤
        (Metric.closedBall (0 : Vel × carlemanE0) (3 * 2 ^ (k + 1))).indicator (fun _ => C) ω := by
  classical
  set ρ₀ := r₁ * ((1 - S)⁻¹ + 1) with hρ₀
  have hS0 : 0 < 1 - S := by linarith
  have hρ₀0 : 0 ≤ ρ₀ := by positivity
  set R' := 4 * (2 : ℝ) ^ (k + 1) + ρ₀ + r₁
  obtain ⟨CB, hCB⟩ := (isCompact_closedBall (0 : Vel) R').exists_bound_of_continuousOn
    B_continuous.continuousOn
  obtain ⟨CD, hCD⟩ := (isCompact_closedBall (0 : Vel) R').exists_bound_of_continuousOn
    D_continuous.continuousOn
  obtain ⟨CH, hCH0, hCH⟩ := H_le
  set Wm := CH * max CB 0 + 1
  set Dm := 2 * max CD 1 + 1
  have hWm : 0 ≤ Wm := by positivity
  have hpt : ∀ (t : ℝ) (x v : Vel), ‖v‖ ≤ R' → Wstar t x v ≤ Wm ∧ 2 * D v + 1 ≤ Dm := by
    intro t x v hv
    have hb : v ∈ Metric.closedBall (0 : Vel) R' := mem_closedBall_zero_iff.mpr hv
    constructor
    · have hB := hCB _ hb
      rw [Real.norm_eq_abs] at hB
      have h2 : B v ≤ max CB 0 := ((le_abs_self _).trans hB).trans (le_max_left _ _)
      have h1 : H t x v ≤ CH * max CB 0 :=
        (hCH t x v).trans (mul_le_mul_of_nonneg_left h2 hCH0.le)
      exact add_le_add h1 (Pstar_le_one _)
    · have := hCD _ hb
      rw [Real.norm_eq_abs] at this
      have := (le_abs_self _).trans this
      have := le_max_left CD 1
      linarith
  refine ⟨Wm * Wm * Dm ^ 8, by positivity, fun t ht n z ω hω => ?_⟩
  unfold carlemanBnd
  split_ifs with hb
  swap
  · exact indicator_nonneg (fun _ _ => by positivity) _
  obtain ⟨hcond, hreg⟩ := hb
  set u := ω.1 with hu
  have hl4 : 4 ≤ ‖u‖ := by linarith [hcond.1, show 0 ≤ 8 * ρ₀ by positivity]
  have hl0 : 0 < ‖u‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp hl0
  have hpk : ‖u‖ < 2 ^ (k + 1) := hω.2
  obtain ⟨hK, -⟩ := carleman_region_K hS ht hr₁ (by linarith) hcond.1 hreg
  set p := carlemanLp (τ t) u z + carlemanP0 u (carlemanY0 ω) with hp
  have hp1 : p.1 = carlemanN u := by simp [hp, carlemanLp_apply]
  have hp2 : p.2.1 = ‖u‖⁻¹ • carlemanY0 ω := by simp [hp, carlemanLp_apply]
  have hK2 : ‖p.2.1‖ ≤ 3 := mem_closedBall_zero_iff.mp hK.2.1
  -- the plane variable
  have hk3 : 1 + ⟪carlemanE3, carlemanN u⟫ ≠ 0 := by
    have := hcond.2; rw [real_inner_comm] at this; linarith
  have hy0 : ‖carlemanY0 ω‖ = ‖(ω.2 : Vel)‖ :=
    carlemanRot_norm carlemanE3_norm (carlemanN_norm hu0) hk3 _
  have hy0le : ‖carlemanY0 ω‖ ≤ 3 * ‖u‖ := by
    rw [hp2, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hl0] at hK2
    linarith
  have hmem : ω ∈ Metric.closedBall (0 : Vel × carlemanE0) (3 * 2 ^ (k + 1)) := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le (by linarith) ?_
    rw [← Submodule.norm_coe, ← hy0]
    linarith
  rw [indicator_of_mem hmem]
  -- the slow point
  have hpO : p ∈ carlemanO := carlemanK_sub hK
  have hp1n : ‖p.1‖ = 1 := by rw [hp1]; exact carlemanN_norm hu0
  have hg4 : ‖carlemanG4 p‖ ≤ 3 := by
    unfold carlemanG4
    have := carlemanO_inner_pos hpO
    rw [carlemanRot_norm hp1n (carlemanN_norm (carlemanEv_ne hpO)) (by linarith)]
    exact hK2
  have hz : ‖z‖ ≤ r₁ := hreg.1
  have hz2 : ‖z.2‖ ≤ r₁ := (norm_snd_le z).trans hz
  have hslow : ‖(carlemanSlow t u (carlemanY0 ω) z).2‖ ≤ R' := by
    show ‖z.2 + ‖u‖ • carlemanG4 p‖ ≤ R'
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_norm]
    have : ‖u‖ * ‖carlemanG4 p‖ ≤ ‖u‖ * 3 := mul_le_mul_of_nonneg_left hg4 hl0.le
    linarith
  have hfast : ‖u - (τ t)⁻¹ • z.1‖ ≤ R' := by
    refine (norm_sub_le _ _).trans ?_
    have := (carleman_shift_norm hS ht hz).1
    linarith
  obtain ⟨hW1, -⟩ := hpt t z.1 _ hfast
  obtain ⟨hW2, hD2⟩ := hpt t (carlemanSlow t u (carlemanY0 ω) z).1 _ hslow
  have hinv : (‖u‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have h1 := Wstar_pos t z.1 (u - (τ t)⁻¹ • z.1)
  have h2 := Wstar_pos t (carlemanSlow t u (carlemanY0 ω) z).1 (carlemanSlow t u (carlemanY0 ω) z).2
  have h3 := one_le_D (carlemanSlow t u (carlemanY0 ω) z).2
  calc (‖u‖ ^ 2)⁻¹ * Wstar t z.1 (u - (τ t)⁻¹ • z.1) *
        Wstar t (carlemanSlow t u (carlemanY0 ω) z).1 (carlemanSlow t u (carlemanY0 ω) z).2 *
        (2 * D (carlemanSlow t u (carlemanY0 ω) z).2 + 1) ^ 8
      ≤ 1 * Wm * Wm * Dm ^ 8 := by gcongr
    _ = Wm * Wm * Dm ^ 8 := by ring

/-- One dyadic piece of the gain difference is `C⁸` and its derivatives are the
integrals of the derivatives of the integrand over the piece. -/
theorem carleman_fk_smooth {S : ℝ} (hS : S < 1) {r₁ lam0 : ℝ} (hr₁ : 0 ≤ r₁)
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) {η : Vel × Vel → ℝ}
    (hη : ContDiff ℝ 8 η) {Cη : ℝ} (hCη : 0 ≤ Cη) (hηj : ∀ z, carlemanJet η z Cη 1)
    (hη0 : ∀ z, r₁ < ‖z‖ → η z = 0) {g : Gas} {t M : ℝ} (ht : t ∈ Icc 0 S)
    (hM : jetNorm g t ≤ ENNReal.ofReal M) (hM0 : 0 ≤ M)
    (hc : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2)) {n m : ℕ} (hnm : n ≤ m) (k : ℕ) :
    ContDiff ℝ 8 (fun z => ∫ ω, (carlemanPiece k).indicator
        (fun ω => carlemanPhi g t n m η lam0 z ω) ω) ∧
      ∀ j ≤ 8, ∀ z, iteratedFDeriv ℝ j (fun z => ∫ ω, (carlemanPiece k).indicator
          (fun ω => carlemanPhi g t n m η lam0 z ω) ω) z =
        ∫ ω, (carlemanPiece k).indicator
          (fun ω => iteratedFDeriv ℝ j (fun z => carlemanPhi g t n m η lam0 z ω) z) ω := by
  classical
  obtain ⟨A, hA, hbound⟩ := carleman_phi_bound (lam0 := lam0) hS hr₁ (by linarith) hη hCη hηj hη0
  obtain ⟨C, hC, hdom⟩ := carlemanPiece_bnd_le hS hr₁ hlam0 k
  set T := Metric.closedBall (0 : Vel × carlemanE0) (3 * 2 ^ (k + 1))
  set Φ : Vel × Vel → Vel × carlemanE0 → ℝ := fun z ω =>
    (carlemanPiece k).indicator (fun ω => carlemanPhi g t n m η lam0 z ω) ω with hΦ
  have hfun : ∀ ω, (fun z => Φ z ω) =
      (carlemanPiece k).indicator (fun ω => fun z => carlemanPhi g t n m η lam0 z ω) ω := by
    intro ω
    by_cases hω : ω ∈ carlemanPiece k
    · funext z; simp only [hΦ, indicator_of_mem hω]
    · funext z; simp only [hΦ, indicator_of_notMem hω, Pi.zero_apply]
  have hder : ∀ j ω z, iteratedFDeriv ℝ j (fun z => Φ z ω) z = (carlemanPiece k).indicator
      (fun ω => iteratedFDeriv ℝ j (fun z => carlemanPhi g t n m η lam0 z ω) z) ω := by
    intro j ω z
    rw [hfun ω]
    by_cases hω : ω ∈ carlemanPiece k
    · simp only [indicator_of_mem hω]
    · simp only [indicator_of_notMem hω]
      simp
  have hU : IsOpen (univ : Set (Vel × Vel)) := isOpen_univ
  have hsm : ∀ ω, ContDiffOn ℝ (8 : ℕ) (fun z => Φ z ω) univ := by
    intro ω
    refine ContDiff.contDiffOn ?_
    rw [hfun ω]
    by_cases hω : ω ∈ carlemanPiece k
    · rw [indicator_of_mem hω]
      unfold carlemanPhi
      by_cases hcond : carlemanCond lam0 ω.1
      · simp only [hcond, ite_true]
        have hu0 : ω.1 ≠ 0 := by
          have : 0 ≤ 8 * (r₁ * ((1 - S)⁻¹ + 1)) := by
            have : 0 < 1 - S := by linarith
            positivity
          exact norm_pos_iff.mp (by linarith [hcond.1])
        exact carlemanPhiF_contDiff (y0 := carlemanY0 ω) hη hc hu0 n m
      · simp only [hcond, ite_false]
        exact contDiff_const
    · rw [indicator_of_notMem hω]
      exact contDiff_const
  have hmeas : ∀ j ≤ 8, ∀ z ∈ (univ : Set (Vel × Vel)), AEStronglyMeasurable
      (fun ω => iteratedFDeriv ℝ j (fun z => Φ z ω) z) (volume : Measure (Vel × carlemanE0)) :=
    fun j hj z hz => (carleman_sm_iteratedFDeriv hU hsm (fun z _ =>
      ((carlemanPhi_measurable hc n m η lam0 z).indicator
        (carlemanPiece_measurable k)).stronglyMeasurable) j hj z hz).aestronglyMeasurable
  have hT : MeasurableSet T := measurableSet_closedBall
  have hμ : (volume : Measure (Vel × carlemanE0)) T ≠ ⊤ := measure_closedBall_lt_top.ne
  have hb : Integrable (T.indicator (fun _ => A * M ^ 2 * C)) (volume : Measure (Vel × carlemanE0)) :=
    (integrableOn_const (C := A * M ^ 2 * C) hμ).integrable_indicator hT
  have hbd : ∀ j ≤ 8, ∀ z ∈ (univ : Set (Vel × Vel)), ∀ ω,
      ‖iteratedFDeriv ℝ j (fun z => Φ z ω) z‖ ≤ T.indicator (fun _ => A * M ^ 2 * C) ω := by
    intro j hj z _ ω
    rw [hder]
    by_cases hω : ω ∈ carlemanPiece k
    · rw [indicator_of_mem hω]
      refine (hbound g t M n m hnm ht hM hM0 hc ω z j hj).trans ?_
      have h1 := hdom t ht n z ω hω
      by_cases hωT : ω ∈ T
      · rw [indicator_of_mem hωT] at h1 ⊢
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [indicator_of_notMem hωT] at h1 ⊢
        have := carlemanBnd_nonneg t n r₁ lam0 z ω
        have : carlemanBnd t n r₁ lam0 z ω = 0 := le_antisymm h1 this
        rw [this, mul_zero]
    · rw [indicator_of_notMem hω, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  refine ⟨contDiffOn_univ.mp (carleman_contDiffOn_integral hU hsm hmeas hb hbd), fun j hj z => ?_⟩
  rw [carleman_iteratedFDeriv_integral hU hsm hmeas hb hbd j hj z (mem_univ z)]
  exact integral_congr_ae (ae_of_all _ fun ω => hder j ω z)

end BoltzmannBlowup.Torus
