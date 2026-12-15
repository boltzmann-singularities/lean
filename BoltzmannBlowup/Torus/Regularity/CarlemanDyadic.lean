module

public import BoltzmannBlowup.Torus.Regularity.CarlemanBound
public import BoltzmannBlowup.Torus.Regularity.CarlemanCount

/-!
# The dyadic pieces of the bound of the distant gain (§3.2, `eq:dergain`)

On the dyadic piece `2^k ≤ |ũ| < 2^{k+1}` the integral of the bound function
`carlemanBnd` is `O(2^{-k/6})` (`carleman_piece_bound`): on the region the factor
`|ũ|⁻²` is at most `3π` times Carleman's kernel, the scaled slower offset is
`carlemanY`, and the integral returns through `carleman_lintegral_rep` to the
counting integral `carleman_count_tail`. The piece vanishes unless
`n + 1 < 2^{k+3}` (`carlemanBnd_piece_zero`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- Normalisation is invariant under positive scaling. -/
theorem carlemanN_smul_pos {a : ℝ} (ha : 0 < a) (w : Vel) : carlemanN (a • w) = carlemanN w := by
  unfold carlemanN
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one]

/-- The rotation is linear in the rotated vector. -/
theorem carlemanRot_smul (a b : Vel) (c : ℝ) (y : Vel) :
    carlemanRot a b (c • y) = c • carlemanRot a b y := (carlemanRotL a b).map_smul c y

/-- The dyadic piece `2^k ≤ |ũ| < 2^{k+1}`. -/
def carlemanPiece (k : ℕ) : Set (Vel × carlemanE0) := {ω | (2 : ℝ) ^ k ≤ ‖ω.1‖ ∧ ‖ω.1‖ < 2 ^ (k + 1)}

/-- The dyadic pieces are measurable. -/
theorem carlemanPiece_measurable (k : ℕ) : MeasurableSet (carlemanPiece k) := by
  have h : Measurable (fun ω : Vel × carlemanE0 => ‖ω.1‖) := by fun_prop
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

/-- Bounds on the shift `c = x/τ + v` for `‖z‖ ≤ r₁`. -/
theorem carleman_shift_norm {S : ℝ} (hS : S < 1) {t : ℝ} (ht : t ∈ Icc 0 S) {r₁ : ℝ}
    {z : Vel × Vel} (hz : ‖z‖ ≤ r₁) :
    ‖(τ t)⁻¹ • z.1‖ ≤ r₁ * ((1 - S)⁻¹ + 1) ∧ ‖(τ t)⁻¹ • z.1 + z.2‖ ≤ r₁ * ((1 - S)⁻¹ + 1) := by
  have hτ0 : 1 - S ≤ τ t := by unfold τ; linarith [ht.2]
  have hS0 : 0 < 1 - S := by linarith
  have hτp : 0 < τ t := lt_of_lt_of_le hS0 hτ0
  have h1 : ‖z.1‖ ≤ r₁ := (norm_fst_le z).trans hz
  have h2 : ‖z.2‖ ≤ r₁ := (norm_snd_le z).trans hz
  have hr : 0 ≤ r₁ := (norm_nonneg _).trans hz
  have h3 : (τ t)⁻¹ ≤ (1 - S)⁻¹ := inv_anti₀ hS0 hτ0
  have hx : ‖(τ t)⁻¹ • z.1‖ ≤ (1 - S)⁻¹ * r₁ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτp]
    exact mul_le_mul h3 h1 (norm_nonneg _) (by positivity)
  constructor
  · nlinarith
  · exact (norm_add_le _ _).trans (by nlinarith)

/-- The pointwise comparison of the bound with Carleman's integrand. -/
private theorem carlemanBnd_le_rep {S : ℝ} (hS : S < 1) {t : ℝ} (ht : t ∈ Icc 0 S) {n : ℕ} {r₁ lam0 : ℝ}
    (hr₁ : 0 ≤ r₁) (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) (z : Vel × Vel)
    (hz : ‖z‖ ≤ r₁) {k : ℕ} (ω : Vel × carlemanE0) (hω : ω ∈ carlemanPiece k) :
    ENNReal.ofReal (carlemanBnd t n r₁ lam0 z ω) ≤ ENNReal.ofReal (3 * Real.pi) *
      (open scoped Classical in
      if ω.1 ∈ carlemanGood ((τ t)⁻¹ • z.1 + z.2) then
        ENNReal.ofReal (carlemanJ ‖ω.1 - ((τ t)⁻¹ • z.1 + z.2)‖ ‖(ω.2 : Vel)‖) *
          carlemanCountF t z.1 z.2 ((2 : ℝ) ^ k - r₁ * ((1 - S)⁻¹ + 1))
            (z.2 + (ω.1 - ((τ t)⁻¹ • z.1 + z.2)))
            (z.2 + carlemanY ((τ t)⁻¹ • z.1 + z.2) ω.1 ω.2) else 0) := by
  classical
  unfold carlemanBnd
  by_cases hb : carlemanCond lam0 ω.1 ∧ carlemanRegion t n r₁ ω.1 (carlemanY0 ω) z
  swap
  · rw [ite_eq_right hb]; simp
  rw [ite_eq_left hb]
  obtain ⟨hcond, hreg⟩ := hb
  set ρ₀ := r₁ * ((1 - S)⁻¹ + 1) with hρ₀
  have hρ₀0 : 0 ≤ ρ₀ := by have : 0 < 1 - S := by linarith
                           positivity
  set u := ω.1
  set c := (τ t)⁻¹ • z.1 + z.2 with hc
  set lam := ‖u‖ with hlam
  have hlam1 : lam0 < lam := hcond.1
  have hl0 : 0 < lam := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp hl0
  obtain ⟨hxs, hcs0⟩ := carleman_shift_norm hS ht hz
  have hcs : ‖c‖ ≤ ρ₀ := hcs0
  obtain ⟨hK, hE⟩ := carleman_region_K hS ht hr₁ (by linarith) hcond.1 hreg
  set p := carlemanLp (τ t) u z + carlemanP0 u (carlemanY0 ω) with hp
  have hpO : p ∈ carlemanO := carlemanK_sub hK
  -- `ũ ∈ Good c`
  have hcu : u ≠ c := by
    intro h; rw [← h] at hcs; linarith
  have huc0 : u - c ≠ 0 := sub_ne_zero.mpr hcu
  have hNE : carlemanN (carlemanEv p) = carlemanN (u - c) := by
    rw [hE, carlemanN_smul_pos (inv_pos.mpr hl0)]
  have hp1 : p.1 = carlemanN u := by simp [hp, carlemanLp_apply]
  have hinner : 0 < ⟪carlemanN u, carlemanN (u - c)⟫ := by
    have := carlemanO_inner_pos hpO
    rwa [hNE, hp1] at this
  have hgood : u ∈ carlemanGood c := ⟨⟨⟨hu0, hcu⟩, hcond.2⟩, show -1 < _ by linarith⟩
  rw [ite_eq_left hgood]
  -- the slow point
  have hslow : carlemanSlow t u (carlemanY0 ω) z = (z.1, z.2 + carlemanY c u ω.2) := by
    unfold carlemanSlow carlemanG4
    rw [← hp, hNE, hp1]
    have hσ : p.2.1 = lam⁻¹ • carlemanY0 ω := by simp [hp, carlemanLp_apply, hlam]
    rw [hσ, carlemanRot_smul, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
    rfl
  rw [hslow]
  -- norms
  have hgd := carlemanGood_data hgood
  have hy0 : ‖carlemanY0 ω‖ = ‖(ω.2 : Vel)‖ := carlemanRot_norm carlemanE3_norm hgd.2.2.1 hgd.2.2.2.2.1 _
  have hYn : ‖carlemanY c u ω.2‖ = ‖(ω.2 : Vel)‖ := carlemanY_norm hgood _
  have hreg2 := hreg.2.1
  rw [hE, norm_smul, norm_smul, norm_inv, norm_norm, hy0] at hreg2
  set ρ := ‖u - c‖ with hρ
  set σ := ‖(ω.2 : Vel)‖ with hσ
  have hρ0 : 0 < ρ := norm_pos_iff.mpr huc0
  have hσρ : σ ^ 2 ≤ 3 * ρ ^ 2 := by
    have : (lam⁻¹ * σ) ^ 2 ≤ 3 * (lam⁻¹ * ρ) ^ 2 := hreg2
    rw [mul_pow, mul_pow] at this
    have hl2 : 0 < (lam⁻¹) ^ 2 := by positivity
    nlinarith
  have hρl : ρ ≤ 9 / 8 * lam := by
    have : ρ ≤ lam + ‖c‖ := by rw [hρ]; exact (norm_sub_le _ _)
    have : 8 * ρ₀ ≤ lam := by linarith
    linarith
  -- count conditions
  have hfast : z.2 + (u - c) = u - (τ t)⁻¹ • z.1 := by rw [hc]; abel
  have hL : (2 : ℝ) ^ k - ρ₀ ≤ ‖z.2 + (u - c)‖ := by
    rw [hfast]
    have := norm_sub_norm_le u ((τ t)⁻¹ • z.1)
    have := hω.1
    linarith
  have hcnt : carlemanCountF t z.1 z.2 ((2 : ℝ) ^ k - ρ₀) (z.2 + (u - c)) (z.2 + carlemanY c u ω.2) =
      ENNReal.ofReal (Wstar t z.1 (z.2 + (u - c)) * Wstar t z.1 (z.2 + carlemanY c u ω.2) *
        (2 * D (z.2 + carlemanY c u ω.2) + 1) ^ 8) := by
    unfold carlemanCountF
    rw [indicator_of_mem]
    refine ⟨hL, ?_⟩
    simp only [add_sub_cancel_left]
    rw [hYn]; exact hσρ
  rw [hcnt, hfast, ← ENNReal.ofReal_mul (carlemanJ_nonneg _ _ hρ0.le),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the kernel comparison
  have hW := mul_pos (mul_pos (Wstar_pos t z.1 (u - (τ t)⁻¹ • z.1))
    (Wstar_pos t z.1 (z.2 + carlemanY c u ω.2)))
    (pow_pos (by have := one_le_D (z.2 + carlemanY c u ω.2); linarith :
      (0 : ℝ) < 2 * D (z.2 + carlemanY c u ω.2) + 1) 8)
  have hJ : (lam ^ 2)⁻¹ ≤ 3 * Real.pi * carlemanJ ρ σ := by
    unfold carlemanJ
    have hsq : Real.sqrt (ρ ^ 2 + σ ^ 2) ≤ 2 * ρ := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hsq0 : 0 < Real.sqrt (ρ ^ 2 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [mul_one_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have : ρ * Real.sqrt (ρ ^ 2 + σ ^ 2) ≤ 3 * lam ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  calc (lam ^ 2)⁻¹ * Wstar t z.1 (u - (τ t)⁻¹ • z.1) * Wstar t z.1 (z.2 + carlemanY c u ω.2) *
        (2 * D (z.2 + carlemanY c u ω.2) + 1) ^ 8
      = (lam ^ 2)⁻¹ * (Wstar t z.1 (u - (τ t)⁻¹ • z.1) * Wstar t z.1 (z.2 + carlemanY c u ω.2) *
        (2 * D (z.2 + carlemanY c u ω.2) + 1) ^ 8) := by ring
    _ ≤ 3 * Real.pi * carlemanJ ρ σ * (Wstar t z.1 (u - (τ t)⁻¹ • z.1) *
        Wstar t z.1 (z.2 + carlemanY c u ω.2) * (2 * D (z.2 + carlemanY c u ω.2) + 1) ^ 8) :=
        mul_le_mul_of_nonneg_right hJ hW.le
    _ = _ := by ring

/-- The bound function vanishes on the dyadic pieces with `2^{k+3} ≤ n + 1`. -/
theorem carlemanBnd_piece_zero {S : ℝ} (hS : S < 1) {t : ℝ} (ht : t ∈ Icc 0 S) {n : ℕ}
    {r₁ lam0 : ℝ} (hr₁ : 0 ≤ r₁) (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0)
    (z : Vel × Vel) {k : ℕ} (ω : Vel × carlemanE0) (hω : ω ∈ carlemanPiece k)
    (hn : (2 : ℝ) ^ (k + 3) ≤ (n : ℝ) + 1) : carlemanBnd t n r₁ lam0 z ω = 0 := by
  classical
  unfold carlemanBnd
  refine ite_eq_right fun hb => ?_
  obtain ⟨hcond, hreg⟩ := hb
  set ρ₀ := r₁ * ((1 - S)⁻¹ + 1) with hρ₀
  have hρ₀0 : 0 ≤ ρ₀ := by
    have : 0 < 1 - S := by linarith
    positivity
  have hl0 : 0 < ‖ω.1‖ := by linarith [hcond.1]
  obtain ⟨-, hE⟩ := carleman_region_K hS ht hr₁ (by linarith) hcond.1 hreg
  obtain ⟨-, hcs⟩ := carleman_shift_norm hS ht hreg.1
  have hreg2 := hreg.2.1
  have hreg3 := hreg.2.2
  set p := carlemanLp (τ t) ω.1 z + carlemanP0 ω.1 (carlemanY0 ω)
  have hσ : p.2.1 = ‖ω.1‖⁻¹ • carlemanY0 ω := by simp [p, carlemanLp_apply]
  have hEn : ‖carlemanEv p‖ ≤ 9 / 8 := by
    rw [hE, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hl0]
    have := norm_sub_le ω.1 ((τ t)⁻¹ • z.1 + z.2)
    nlinarith [hcond.1]
  have hg1 : carlemanG1 p ≤ 9 / 4 := by
    unfold carlemanG1
    rw [hσ, Real.sqrt_le_left (by norm_num)]
    nlinarith [norm_nonneg (carlemanEv p)]
  have h1 : ‖ω.1‖ * carlemanG1 p < 2 ^ (k + 1) * (9 / 4) := by
    have hg0 : 0 ≤ carlemanG1 p := Real.sqrt_nonneg _
    calc ‖ω.1‖ * carlemanG1 p ≤ ‖ω.1‖ * (9 / 4) := mul_le_mul_of_nonneg_left hg1 hl0.le
      _ < 2 ^ (k + 1) * (9 / 4) := by have := hω.2; linarith
  have h2 : (2 : ℝ) ^ (k + 1) * (9 / 4) ≤ 2 ^ (k + 3) := by
    rw [pow_add, pow_add]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  linarith

/-- The integral of the bound function over a dyadic piece. -/
theorem carleman_piece_bound {S : ℝ} (hS : S < 1) {r₁ lam0 : ℝ} (hr₁ : 0 ≤ r₁)
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ (n : ℕ) (z : Vel × Vel) (k : ℕ),
      ∫⁻ ω in carlemanPiece k, ENNReal.ofReal (carlemanBnd t n r₁ lam0 z ω) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ k) ^ (-(1 / 6 : ℝ))) := by
  classical
  obtain ⟨Cc, hCc, hcount⟩ := carleman_count_tail S hS r₁
  refine ⟨3 * Real.pi * Cc * 2, by positivity, fun t ht n z k => ?_⟩
  set ρ₀ := r₁ * ((1 - S)⁻¹ + 1) with hρ₀
  have hρ₀0 : 0 ≤ ρ₀ := by
    have : 0 < 1 - S := by linarith
    positivity
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  -- trivial cases
  by_cases hz : ‖z‖ ≤ r₁
  swap
  · have : ∀ ω, carlemanBnd t n r₁ lam0 z ω = 0 := fun ω => by
      unfold carlemanBnd; exact ite_eq_right fun hb => hz hb.2.1
    simp [this]
  by_cases hk : 4 * ρ₀ + 2 ≤ (2 : ℝ) ^ k
  swap
  · have : ∀ ω ∈ carlemanPiece k, carlemanBnd t n r₁ lam0 z ω = 0 := fun ω hω => by
      unfold carlemanBnd
      refine ite_eq_right fun hb => ?_
      have h1 := hb.1.1
      have h2 := hω.2
      rw [pow_succ] at h2
      push Not at hk
      linarith
    rw [setLIntegral_congr_fun (carlemanPiece_measurable k) (g := fun _ => 0)
      (fun ω hω => by simp [this ω hω])]
    simp
  set L := (2 : ℝ) ^ k - ρ₀ with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL2 : (2 : ℝ) ^ k / 2 ≤ L := by linarith
  set c := (τ t)⁻¹ • z.1 + z.2
  have hF := carlemanCountF_measurable t z.1 z.2 L
  calc ∫⁻ ω in carlemanPiece k, ENNReal.ofReal (carlemanBnd t n r₁ lam0 z ω)
      ≤ ∫⁻ ω in carlemanPiece k, ENNReal.ofReal (3 * Real.pi) *
          (if ω.1 ∈ carlemanGood c then ENNReal.ofReal (carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖) *
            carlemanCountF t z.1 z.2 L (z.2 + (ω.1 - c)) (z.2 + carlemanY c ω.1 ω.2) else 0) :=
        setLIntegral_mono' (carlemanPiece_measurable k) fun ω hω =>
          carlemanBnd_le_rep hS ht hr₁ hlam0 z hz ω hω
    _ ≤ ∫⁻ ω : Vel × carlemanE0, ENNReal.ofReal (3 * Real.pi) *
          (if ω.1 ∈ carlemanGood c then ENNReal.ofReal (carlemanJ ‖ω.1 - c‖ ‖(ω.2 : Vel)‖) *
            carlemanCountF t z.1 z.2 L (z.2 + (ω.1 - c)) (z.2 + carlemanY c ω.1 ω.2) else 0) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (3 * Real.pi) * ∫⁻ p, carlemanCountF t z.1 z.2 L
          (postV z.2 p.1 p.2.val) (postW z.2 p.1 p.2.val) ∂collisionMeasure := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, carleman_lintegral_rep z.2 c hF]
    _ ≤ ENNReal.ofReal (3 * Real.pi) * ENNReal.ofReal (Cc * L ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_right (hcount t ht z.1 z.2 ((norm_snd_le z).trans hz) L hL1) _
    _ ≤ ENNReal.ofReal (3 * Real.pi * Cc * 2 * ((2 : ℝ) ^ k) ^ (-(1 / 6 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : L ^ (-(1 / 6 : ℝ)) ≤ ((2 : ℝ) ^ k / 2) ^ (-(1 / 6 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hL2 (by norm_num)
        have h2 : ((2 : ℝ) ^ k / 2) ^ (-(1 / 6 : ℝ)) =
            ((2 : ℝ) ^ k) ^ (-(1 / 6 : ℝ)) * (2 : ℝ) ^ (1 / 6 : ℝ) := by
          rw [Real.div_rpow hpk.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul]
        have h3 : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (show (1 / 6 : ℝ) ≤ 1 by norm_num)
          simpa using this
        have h4 : 0 ≤ ((2 : ℝ) ^ k) ^ (-(1 / 6 : ℝ)) := by positivity
        have h5 : 0 ≤ 3 * Real.pi * Cc := by positivity
        calc 3 * Real.pi * (Cc * L ^ (-(1 / 6 : ℝ)))
            ≤ 3 * Real.pi * (Cc * (((2 : ℝ) ^ k) ^ (-(1 / 6 : ℝ)) * 2)) := by
              rw [h2] at h1
              gcongr
              exact h1.trans (mul_le_mul_of_nonneg_left h3 h4)
          _ = _ := by ring

end BoltzmannBlowup.Torus
