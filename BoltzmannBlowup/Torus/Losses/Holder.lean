module

public import BoltzmannBlowup.Torus.Losses.Base

/-!
# Local Hölder norms for the losses

Tools for the Hölder loss `eq:holder` (1.4) in §4.5.

* `loss_bdd_periodic`: continuous `ℤ³`-periodic functions are bounded.
* `loss_holderNorm_lt_top`: the `C^{2,α}(U)` norm of a `C³` periodic function
  is finite for `0 ≤ α ≤ 1`, since its Hessian is bounded and Lipschitz.
* `loss_fourth_le_holder`: the centred fourth difference along a segment in
  `U` is at most `32 [D²g]_α |h|^{2+α}`, by Taylor's formula at degree two
  along the segment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- Continuous `ℤ³`-periodic functions are bounded. -/
theorem loss_bdd_periodic {E : Type*} [NormedAddCommGroup E] {u : Vel → E} (hu : Continuous u)
    (hper : ∀ x (k : Lattice), u (x + lat k) = u x) : ∃ M : ℝ, ∀ x, ‖u x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vel) 2).exists_bound_of_continuousOn
    hu.continuousOn
  refine ⟨M, fun x => ?_⟩
  set k : Lattice := fun i => ⌊x i⌋
  have hy : x - lat k ∈ Metric.closedBall (0 : Vel) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hi : ∀ i, 0 ≤ (x - lat k) i ∧ (x - lat k) i < 1 := by
      intro i
      simp only [PiLp.sub_apply, lat_apply, k]
      exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
    have hsq : ‖x - lat k‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hsq
  have := hM _ hy
  rwa [← hper (x - lat k) k, sub_add_cancel] at this

/-- Periodicity passes to the derivative. -/
theorem loss_fderiv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Vel → E}
    (hper : ∀ x (k : Lattice), u (x + lat k) = u x) (x : Vel) (k : Lattice) :
    fderiv ℝ u (x + lat k) = fderiv ℝ u x := by
  have : (fun y => u (y + lat k)) = u := funext fun y => hper y k
  rw [← fderiv_comp_add_right (f := u) (x := x) (lat k), this]

/-- Periodicity passes to iterated derivatives. -/
private theorem loss_iteratedFDeriv_periodic {u : Vel → ℝ}
    (hper : ∀ x (k : Lattice), u (x + lat k) = u x) (n : ℕ) (x : Vel) (k : Lattice) :
    iteratedFDeriv ℝ n u (x + lat k) = iteratedFDeriv ℝ n u x := by
  have : (fun y => u (y + lat k)) = u := funext fun y => hper y k
  rw [← iteratedFDeriv_comp_add_right (f := u) n (lat k) x, this]

/-- The Hölder bound on the Hessian contained in a finite `C^{2,α}(U)` norm. -/
private theorem loss_holder_pt {g : Vel → ℝ} {U : Set Vel} {α : ℝ} (hH : holderNorm α U g ≠ ⊤)
    {x y : Vel} (hx : x ∈ U) (hy : y ∈ U) :
    ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ ≤
      (holderNorm α U g).toReal * ‖x - y‖ ^ α := by
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg le_rfl _)
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have h1 : ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ₑ / ENNReal.ofReal (‖x - y‖ ^ α) ≤
      holderNorm α U g := by
    unfold holderNorm
    refine le_trans ?_ le_add_self
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy le_rfl))
  rw [ENNReal.div_le_iff (by simp; positivity) ENNReal.ofReal_ne_top] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hH ENNReal.ofReal_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_eNorm] at h2

/-- Finiteness of the `C^{2,α}(U)` norm of a `C³` periodic function. -/
theorem loss_holderNorm_lt_top {g : Vel → ℝ} (hg : ContDiff ℝ 3 g)
    (hper : ∀ x (k : Lattice), g (x + lat k) = g x) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (U : Set Vel) : holderNorm α U g < ⊤ := by
  obtain ⟨M0, hM0⟩ := loss_bdd_periodic hg.continuous hper
  obtain ⟨M1, hM1⟩ := loss_bdd_periodic (hg.continuous_fderiv (by norm_num))
    (loss_fderiv_periodic hper)
  obtain ⟨M2, hM2⟩ := loss_bdd_periodic (hg.continuous_iteratedFDeriv (m := 2) (by norm_num))
    (loss_iteratedFDeriv_periodic hper 2)
  have h2 : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 g) :=
    hg.iteratedFDeriv_right (by norm_num)
  obtain ⟨M3, hM3⟩ := loss_bdd_periodic (h2.continuous_fderiv (by norm_num))
    (loss_fderiv_periodic (loss_iteratedFDeriv_periodic hper 2))
  have hM2' : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0)
  have hM3' : 0 ≤ M3 := (norm_nonneg _).trans (hM3 0)
  unfold holderNorm
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (iSup₂_le fun x _ => ?_) (ENNReal.ofReal_lt_top (r := M0 + M1 + M2))
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hM0 x, hM1 x, hM2 x])
  · refine lt_of_le_of_lt (iSup₂_le fun x _ => iSup₂_le fun y _ => iSup_le fun hxy => ?_)
      (ENNReal.ofReal_lt_top (r := M3 + 2 * M2))
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hlip : ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ ≤ M3 * ‖x - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (h2.differentiable (by norm_num)) z) (fun z _ => hM3 z) (mem_univ y)
        (mem_univ x)
    have hbd : ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ ≤ 2 * M2 :=
      (norm_sub_le _ _).trans (by linarith [hM2 x, hM2 y])
    rcases le_total ‖x - y‖ 1 with h1 | h1
    · have : ‖x - y‖ ≤ ‖x - y‖ ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hr h1 hα1
      nlinarith [Real.rpow_nonneg hr.le α]
    · have : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow h1 hα0
      nlinarith [Real.rpow_nonneg hr.le α]

/-- Taylor's formula at degree two along a ray: with `u(σ) = g(x₀ + σh)`, the
remainder `u(σ) - u(0) - σu'(0) - σ²u''(0)/2` is at most `M σ²` on `[0,2]` if
`|u'' - u''(0)| ≤ M` there. -/
private theorem loss_taylor_ray {g : Vel → ℝ} (hg : ContDiff ℝ 2 g) (x₀ h : Vel) {M : ℝ}
    (hM : ∀ τ ∈ Icc (0 : ℝ) 2, ‖fderiv ℝ (fderiv ℝ g) (x₀ + τ • h) h h -
      fderiv ℝ (fderiv ℝ g) x₀ h h‖ ≤ M) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 2) :
    |g (x₀ + σ • h) - g x₀ - σ * fderiv ℝ g x₀ h - σ ^ 2 / 2 * fderiv ℝ (fderiv ℝ g) x₀ h h|
      ≤ M * σ ^ 2 := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ g) := (hg.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num)
  have hline : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => x₀ + τ • h) h τ := fun τ => by
    simpa using ((hasDerivAt_id τ).smul_const h).const_add x₀
  set a := fderiv ℝ g x₀ h
  set b := fderiv ℝ (fderiv ℝ g) x₀ h h
  -- first derivative of the remainder
  set p' : ℝ → ℝ := fun τ => fderiv ℝ g (x₀ + τ • h) h - a - τ * b
  have hp'd : ∀ τ, HasDerivAt p' (fderiv ℝ (fderiv ℝ g) (x₀ + τ • h) h h - b) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => fderiv ℝ g (x₀ + τ • h))
        (fderiv ℝ (fderiv ℝ g) (x₀ + τ • h) h) τ :=
      (hd2 _).hasFDerivAt.comp_hasDerivAt τ (hline τ)
    have h2 := h1.clm_apply (hasDerivAt_const τ h)
    simp only [map_zero, add_zero] at h2
    have h3 := ((h2.sub_const a).sub ((hasDerivAt_id τ).mul_const b))
    convert h3 using 1
    · funext y; simp only [p', Pi.sub_apply, id]
    · ring
  set p : ℝ → ℝ := fun τ => g (x₀ + τ • h) - g x₀ - τ * a - τ ^ 2 / 2 * b
  have hpd : ∀ τ, HasDerivAt p (p' τ) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => g (x₀ + τ • h)) (fderiv ℝ g (x₀ + τ • h) h) τ :=
      (hd1 _).hasFDerivAt.comp_hasDerivAt τ (hline τ)
    have h2 := ((h1.sub_const (g x₀)).sub ((hasDerivAt_id τ).mul_const a)).sub
      (((hasDerivAt_pow 2 τ).div_const 2).mul_const b)
    convert h2 using 1
    · funext y; simp only [p, Pi.sub_apply, id]
    · simp only [p']; push_cast; ring
  -- `|p'(τ)| ≤ M τ`
  have hp'b : ∀ τ ∈ Icc (0 : ℝ) σ, ‖p' τ‖ ≤ M * τ := by
    intro τ hτ
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := p') (a := 0) (b := σ)
      (fun x _ => (hp'd x).hasDerivWithinAt) (fun x hx => hM x ⟨hx.1, hx.2.le.trans hσ.2⟩) τ hτ
    have h0 : p' 0 = 0 := by
      simp only [p', zero_smul, add_zero, zero_mul, sub_zero]; exact sub_self _
    rwa [h0, sub_zero, sub_zero] at this
  have hpb := norm_image_sub_le_of_norm_deriv_le_segment' (f := p) (a := 0) (b := σ) (C := M * σ)
    (fun x _ => (hpd x).hasDerivWithinAt)
    (fun x hx => (hp'b x ⟨hx.1, hx.2.le⟩).trans (by
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by norm_num⟩)
      exact mul_le_mul_of_nonneg_left hx.2.le hM0)) σ ⟨hσ.1, le_rfl⟩
  simp only [p, zero_smul, add_zero, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero, Real.norm_eq_abs] at hpb
  calc _ ≤ M * σ * σ := hpb
    _ = M * σ ^ 2 := by ring

/-- The centred fourth difference along a segment in `U` is controlled by the
Hölder seminorm of the Hessian: `|Δ⁴_h g(x₀)| ≤ 32 ‖g‖_{C^{2,α}(U)} |h|^{2+α}`. -/
theorem loss_fourth_le_holder {g : Vel → ℝ} (hg : ContDiff ℝ 2 g) {U : Set Vel} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) {x₀ h : Vel} (hseg : ∀ s : ℝ, |s| ≤ 2 → x₀ + s • h ∈ U) :
    ENNReal.ofReal |lossFourth g x₀ h| ≤
      32 * holderNorm α U g * ENNReal.ofReal (‖h‖ ^ (2 + α)) := by
  set H := holderNorm α U g
  by_cases hH : H = ⊤
  · by_cases h0 : h = 0
    · subst h0; simp [lossFourth]; ring_nf; simp
    · have : ENNReal.ofReal (‖h‖ ^ (2 + α)) ≠ 0 := by
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact Real.rpow_pos_of_pos (norm_pos_iff.mpr h0) _
      rw [hH, ENNReal.mul_top (by norm_num), ENNReal.top_mul this]
      exact le_top
  -- the Hölder bound on the second derivative along the two rays
  set S := H.toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  set M := S * 2 * ‖h‖ ^ (2 + α)
  have hx₀ : x₀ ∈ U := by simpa using hseg 0 (by simp)
  have hray : ∀ e : Vel, ‖e‖ = ‖h‖ → (∀ τ ∈ Icc (0 : ℝ) 2, x₀ + τ • e ∈ U) →
      ∀ τ ∈ Icc (0 : ℝ) 2, ‖fderiv ℝ (fderiv ℝ g) (x₀ + τ • e) e e -
        fderiv ℝ (fderiv ℝ g) x₀ e e‖ ≤ M := by
    intro e he hU τ hτ
    have hpt := loss_holder_pt hH (hU τ hτ) hx₀
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1, he] at hpt
    have e1 : fderiv ℝ (fderiv ℝ g) (x₀ + τ • e) e e - fderiv ℝ (fderiv ℝ g) x₀ e e =
        (iteratedFDeriv ℝ 2 g (x₀ + τ • e) - iteratedFDeriv ℝ 2 g x₀) ![e, e] := by
      simp [iteratedFDeriv_two_apply]
    rw [e1]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he]
    have hτα : (τ * ‖h‖) ^ α ≤ 2 * ‖h‖ ^ α := by
      rw [Real.mul_rpow hτ.1 (norm_nonneg _)]
      have : τ ^ α ≤ 2 := by
        calc τ ^ α ≤ 2 ^ α := Real.rpow_le_rpow hτ.1 hτ.2 hα
          _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
          _ = 2 := Real.rpow_one 2
      gcongr
    have hpow : ‖h‖ ^ (2 + α) = ‖h‖ ^ α * (‖h‖ * ‖h‖) := by
      rcases (norm_nonneg h).eq_or_lt with h0 | h0
      · rw [← h0]; simp [Real.zero_rpow (by linarith : (2 + α) ≠ 0)]
      rw [Real.rpow_add h0, Real.rpow_two]; ring
    calc ‖iteratedFDeriv ℝ 2 g (x₀ + τ • e) - iteratedFDeriv ℝ 2 g x₀‖ * (‖h‖ * ‖h‖)
        ≤ S * (τ * ‖h‖) ^ α * (‖h‖ * ‖h‖) := by gcongr
      _ ≤ S * (2 * ‖h‖ ^ α) * (‖h‖ * ‖h‖) := by gcongr
      _ = M := by simp only [M]; rw [hpow]; ring
  have hplus := hray h rfl fun τ hτ => hseg τ (by rw [abs_of_nonneg hτ.1]; exact hτ.2)
  have hminus := hray (-h) (norm_neg h) fun τ hτ => by
    have := hseg (-τ) (by rw [abs_neg, abs_of_nonneg hτ.1]; exact hτ.2)
    rwa [neg_smul, ← smul_neg] at this
  have T1 := loss_taylor_ray hg x₀ h hplus (σ := 1) ⟨by norm_num, by norm_num⟩
  have T2 := loss_taylor_ray hg x₀ h hplus (σ := 2) ⟨by norm_num, by norm_num⟩
  have T3 := loss_taylor_ray hg x₀ (-h) hminus (σ := 1) ⟨by norm_num, by norm_num⟩
  have T4 := loss_taylor_ray hg x₀ (-h) hminus (σ := 2) ⟨by norm_num, by norm_num⟩
  simp only [map_neg, neg_apply, neg_neg, one_smul, smul_neg,
    one_pow] at T1 T2 T3 T4
  have hfour : |lossFourth g x₀ h| ≤ 16 * M := by
    unfold lossFourth
    rw [sub_eq_add_neg x₀ h, sub_eq_add_neg x₀ ((2 : ℝ) • h)]
    rw [abs_le] at T1 T2 T3 T4 ⊢
    constructor <;> nlinarith [T1.1, T1.2, T2.1, T2.2, T3.1, T3.2, T4.1, T4.2]
  calc ENNReal.ofReal |lossFourth g x₀ h| ≤ ENNReal.ofReal (16 * M) :=
        ENNReal.ofReal_le_ofReal hfour
    _ = ENNReal.ofReal 32 * ENNReal.ofReal S * ENNReal.ofReal (‖h‖ ^ (2 + α)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [M]; ring
    _ = _ := by rw [ENNReal.ofReal_toReal hH]; norm_num

end BoltzmannBlowup.Torus
