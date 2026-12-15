module

public import BoltzmannBlowup.Torus.Regularity.DistantRep
public import BoltzmannBlowup.Torus.Regularity.DistantCount

/-!
# The far bound function integrated at the evaluation point (§3.2, `eq:dergain`)

`distantBnd t V n y₀ w ω` is the bound (from `distant_jet`, without its constant and
coefficient sum) on the rescaled derivatives of the far integrand
`distantPhi · · (τ t) V n y₀ w ω` in Carleman's variables `ω = (ũ, s)`.
At the evaluation point `w = (y₀, v)` (shift `c = 0`) its integral in `ω` is
`≲_S P_*(v)` (`distant_lint_bound`), by Carleman's representation backwards
(`carleman_lintegral_rep`) and the counting estimate `distant_count`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

open scoped Classical in
/-- The bound function of the far integrand in the variables `ω = (ũ, s)`:
on the region, `|ũ|⁻² W_*(fast) W_*(slow) (D(slow)/D(v) + 1)⁸`, else `0`. -/
def distantBnd (t V : ℝ) (n : ℕ) (y₀ : Vel) (w : Vel × Vel) (ω : Vel × carlemanE0) : ℝ :=
  if distantCond ω.1 ∧
      distantRegion (τ t) V n y₀ ω.1 (carlemanRot carlemanE3 (carlemanN ω.1) ω.2) w then
    (‖ω.1‖ ^ 2)⁻¹ * Wstar t (w.1 - τ t • w.2) (distantFast (τ t) y₀ ω.1 w).2 *
      Wstar t (w.1 - τ t • w.2)
        (distantSlow (τ t) y₀ ω.1 (carlemanRot carlemanE3 (carlemanN ω.1) ω.2) w).2 *
      (D (distantSlow (τ t) y₀ ω.1 (carlemanRot carlemanE3 (carlemanN ω.1) ω.2) w).2 / D w.2 + 1) ^ 8
  else 0

open scoped Classical in
/-- The pointwise comparison of the far bound function at the evaluation point with
Carleman's integrand of the counting estimate. -/
private theorem distant_lint_point (t : ℝ) (n : ℕ) (w : Vel × Vel) (ω : Vel × carlemanE0) :
    ENNReal.ofReal (distantBnd t (bracket w.2) n w.1 w ω) ≤ ENNReal.ofReal (2 * Real.pi) *
      (if ω.1 ∈ carlemanGood 0 then
        ENNReal.ofReal (carlemanJ ‖ω.1 - 0‖ ‖(ω.2 : Vel)‖) *
          distantCountF t (w.1 - τ t • w.2) w.2 (w.2 + (ω.1 - 0)) (w.2 + carlemanY 0 ω.1 ω.2)
        else 0) := by
  unfold distantBnd
  by_cases hb : distantCond ω.1 ∧
      distantRegion (τ t) (bracket w.2) n w.1 ω.1 (carlemanRot carlemanE3 (carlemanN ω.1) ω.2) w
  swap
  · rw [ite_eq_right hb]; simp
  rw [ite_eq_left hb]
  obtain ⟨hcond, hreg⟩ := hb
  set u := ω.1 with hu
  set s : Vel := (ω.2 : Vel) with hs
  have hc0 : (τ t)⁻¹ • (w.1 - w.1) = 0 := by simp
  have hl0 : 0 < ‖u‖ := by linarith [hcond.1]
  have hu0 : u ≠ 0 := norm_pos_iff.mp hl0
  have hgood : u ∈ carlemanGood 0 := by
    refine ⟨⟨⟨hu0, hu0⟩, hcond.2⟩, ?_⟩
    show -1 < ⟪carlemanN u, carlemanN (u - 0)⟫
    rw [sub_zero, real_inner_self_eq_norm_sq, carlemanN_norm hu0]
    norm_num
  rw [ite_eq_left hgood]
  have hgd := distant_geo_data (τ' := τ t) (y₀ := w.1) (w := w) (by rw [hc0]; norm_num) hcond
    (by rw [hc0]; exact hgood) (s := s)
  rw [hc0, sub_zero] at hgd
  obtain ⟨hY0, hE, hg1, hg4⟩ := hgd
  have hfast : (distantFast (τ t) w.1 u w).2 = w.2 + (u - 0) := by
    simp only [distantFast, hc0, sub_zero]
  have hslow : (distantSlow (τ t) w.1 u (carlemanRot carlemanE3 (carlemanN u) s) w).2 =
      w.2 + carlemanY 0 u s := by
    simp only [distantSlow]; rw [hg4]
  rw [hfast, hslow]
  have hYn : ‖carlemanY 0 u s‖ = ‖s‖ := carlemanY_norm hgood _
  obtain ⟨hreg1, hreg2, -⟩ := hreg
  rw [hE, norm_smul, norm_smul, norm_inv, norm_norm, hY0, inv_mul_cancel₀ hl0.ne'] at hreg1
  rw [hg1, ← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul] at hreg2
  set ρ := ‖u‖ with hρ
  set σ := ‖s‖ with hσ
  have hσρ : σ ^ 2 ≤ 3 * ρ ^ 2 := by
    have : (ρ⁻¹ * σ) ^ 2 ≤ 3 * 1 ^ 2 := hreg1
    rw [mul_pow] at this
    have h2 : (ρ⁻¹) ^ 2 * ρ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hl0.ne', one_pow]
    nlinarith
  have hV : 64 * bracket w.2 ^ 2 ≤ ρ ^ 2 + σ ^ 2 := by
    have h0 : 0 ≤ 8 * bracket w.2 := by
      have := Real.sqrt_nonneg (1 + ‖w.2‖ ^ 2)
      unfold bracket; linarith
    have := Real.sq_sqrt (show 0 ≤ ρ ^ 2 + σ ^ 2 by positivity)
    nlinarith
  have hcnt : distantCountF t (w.1 - τ t • w.2) w.2 (w.2 + (u - 0)) (w.2 + carlemanY 0 u s) =
      ENNReal.ofReal (Wstar t (w.1 - τ t • w.2) (w.2 + (u - 0)) *
        Wstar t (w.1 - τ t • w.2) (w.2 + carlemanY 0 u s) *
        (D (w.2 + carlemanY 0 u s) / D w.2 + 1) ^ 8) := by
    unfold distantCountF
    rw [indicator_of_mem]
    simp only [mem_ofPred_eq, add_sub_cancel_left, sub_zero]
    rw [hYn]
    exact ⟨hV, hσρ⟩
  rw [hcnt, sub_zero, ← ENNReal.ofReal_mul (by unfold carlemanJ; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD : 0 < D (w.2 + carlemanY 0 u s) / D w.2 + 1 := by
    have h1 := one_le_D (w.2 + carlemanY 0 u s)
    have h2 := one_le_D w.2
    have : 0 < D (w.2 + carlemanY 0 u s) / D w.2 := by positivity
    linarith
  have hW := mul_pos (mul_pos (Wstar_pos t (w.1 - τ t • w.2) (w.2 + (u - 0)))
    (Wstar_pos t (w.1 - τ t • w.2) (w.2 + carlemanY 0 u s))) (pow_pos hD 8)
  rw [sub_zero] at hW
  have hJ : (ρ ^ 2)⁻¹ ≤ 2 * Real.pi * carlemanJ ρ σ := by
    unfold carlemanJ
    have hsq : Real.sqrt (ρ ^ 2 + σ ^ 2) ≤ 2 * ρ := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hsq0 : 0 < Real.sqrt (ρ ^ 2 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [mul_one_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have : ρ * Real.sqrt (ρ ^ 2 + σ ^ 2) ≤ 2 * ρ ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  calc (ρ ^ 2)⁻¹ * Wstar t (w.1 - τ t • w.2) (w.2 + u) *
        Wstar t (w.1 - τ t • w.2) (w.2 + carlemanY 0 u s) *
        (D (w.2 + carlemanY 0 u s) / D w.2 + 1) ^ 8
      = (ρ ^ 2)⁻¹ * (Wstar t (w.1 - τ t • w.2) (w.2 + u) *
        Wstar t (w.1 - τ t • w.2) (w.2 + carlemanY 0 u s) *
        (D (w.2 + carlemanY 0 u s) / D w.2 + 1) ^ 8) := by ring
    _ ≤ 2 * Real.pi * carlemanJ ρ σ * (Wstar t (w.1 - τ t • w.2) (w.2 + u) *
        Wstar t (w.1 - τ t • w.2) (w.2 + carlemanY 0 u s) *
        (D (w.2 + carlemanY 0 u s) / D w.2 + 1) ^ 8) := mul_le_mul_of_nonneg_right hJ hW.le
    _ = _ := by ring

/-- The integral of the far bound function at the evaluation point
`w = (y₀, v)` (shift `c = 0`), with the cutoff frozen at `V = ⟨v⟩`, is
`≲_S P_*(v)` uniformly in `n`.
Proof sketch: for `ũ ∈ carlemanGood 0` (a.e.) with `distantCond ũ` and the region,
`distant_geo_data` (with `τ⁻¹ • (y₀ - y₀) = 0`) gives `|y0| = |s|`,
`E = ũ/|ũ|`, `g₁ = |ũ|⁻¹ √(|ũ|² + |s|²)`, `|ũ| g₄ = carlemanY 0 ũ s`; so
`distantFast.2 = v + ũ`, `distantSlow.2 = v + carlemanY 0 ũ s`; the region gives
`|s|² ≤ 3|ũ|²` (so `√(|ũ|²+|s|²) ≤ 2|ũ|` and `|ũ|⁻² ≤ 2π carlemanJ |ũ| |s|`)
and `64 ⟨v⟩² ≤ |ũ|² + |s|²`, `|carlemanY 0 ũ s| = |s|` (`carlemanY_norm`). Hence
`ofReal (distantBnd ..) ≤ ofReal (2π) * ofReal (carlemanJ ‖ũ - 0‖ ‖s‖) *
distantCountF t x v (v + (ũ - 0)) (v + carlemanY 0 ũ s)` a.e. (`x = y₀ - τ v`);
integrate (`lintegral_mono_ae`, `lintegral_const_mul'`), use
`carleman_lintegral_rep v 0 (distantCountF_measurable t x v)` backwards and
`distant_count`; `C = 2π C_count`. -/
theorem distant_lint_bound : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ (n : ℕ)
    (w : Vel × Vel),
    ∫⁻ ω, ENNReal.ofReal (distantBnd t (bracket w.2) n w.1 w ω) ≤
      ENNReal.ofReal (C * Pstar w.2) := by
  classical
  intro S hS
  obtain ⟨Cc, hCc, hcount⟩ := distant_count S hS
  refine ⟨2 * Real.pi * Cc, by positivity, fun t ht n w => ?_⟩
  calc ∫⁻ ω, ENNReal.ofReal (distantBnd t (bracket w.2) n w.1 w ω)
      ≤ ∫⁻ ω : Vel × carlemanE0, ENNReal.ofReal (2 * Real.pi) *
          (if ω.1 ∈ carlemanGood 0 then
            ENNReal.ofReal (carlemanJ ‖ω.1 - 0‖ ‖(ω.2 : Vel)‖) *
              distantCountF t (w.1 - τ t • w.2) w.2 (w.2 + (ω.1 - 0)) (w.2 + carlemanY 0 ω.1 ω.2)
            else 0) := lintegral_mono fun ω => distant_lint_point t n w ω
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ p, distantCountF t (w.1 - τ t • w.2) w.2
          (postV w.2 p.1 p.2.val) (postW w.2 p.1 p.2.val) ∂collisionMeasure := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          carleman_lintegral_rep w.2 0 (distantCountF_measurable t (w.1 - τ t • w.2) w.2)]
    _ ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (Cc * Pstar w.2) := by
        gcongr; exact hcount t ht _ _
    _ = ENNReal.ofReal (2 * Real.pi * Cc * Pstar w.2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

end BoltzmannBlowup.Torus
