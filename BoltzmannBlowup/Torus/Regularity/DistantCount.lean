module

public import BoltzmannBlowup.Torus.Regularity.PlaneStar
public import BoltzmannBlowup.Torus.Regularity.OrderZero
public import BoltzmannBlowup.Torus.Regularity.TailCounting
public import BoltzmannBlowup.Torus.Regularity.DistantCountWeight

/-!
# The counting estimate for the distant gain, uniform in the velocity (§3.2, `eq:dergain`)

The weighted collision integral that dominates the rescaled phase derivatives
of the far part `|q| ≥ 8V` of the gain: the faster outgoing velocity `a`
(`|b - v|² ≤ 3|a - v|²`) carries `W_*(a)`, the slower one `b` carries
`W_*(b) (D(b)/D(v) + 1)⁸`. It is `≲_S P_*(v)` uniformly in `v`
(`distant_count`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The counting integrand of the far part: for outgoing velocities `(a, b)`
with `64⟨v⟩² ≤ |a - v|² + |b - v|²` and `|b - v|² ≤ 3|a - v|²`, the product
`W_*(a) W_*(b) (D(b)/D(v) + 1)⁸`. -/
def distantCountF (t : ℝ) (x v : Vel) (a b : Vel) : ℝ≥0∞ :=
  {p : Vel × Vel | 64 * bracket v ^ 2 ≤ ‖p.1 - v‖ ^ 2 + ‖p.2 - v‖ ^ 2 ∧
      ‖p.2 - v‖ ^ 2 ≤ 3 * ‖p.1 - v‖ ^ 2}.indicator
    (fun p => ENNReal.ofReal (Wstar t x p.1 * Wstar t x p.2 * (D p.2 / D v + 1) ^ 8)) (a, b)

/-- The counting integrand is measurable. -/
theorem distantCountF_measurable (t : ℝ) (x v : Vel) :
    Measurable (Function.uncurry (distantCountF t x v)) := by
  have hW := jetEst_Wstar_slice_measurable t x
  have hs : MeasurableSet {p : Vel × Vel | 64 * bracket v ^ 2 ≤ ‖p.1 - v‖ ^ 2 + ‖p.2 - v‖ ^ 2 ∧
      ‖p.2 - v‖ ^ 2 ≤ 3 * ‖p.1 - v‖ ^ 2} := by
    have h1 : Measurable (fun p : Vel × Vel => ‖p.1 - v‖ ^ 2 + ‖p.2 - v‖ ^ 2) := by fun_prop
    have h2 : Measurable (fun p : Vel × Vel => ‖p.2 - v‖ ^ 2) := by fun_prop
    have h3 : Measurable (fun p : Vel × Vel => 3 * ‖p.1 - v‖ ^ 2) := by fun_prop
    exact (measurableSet_le measurable_const h1).inter (measurableSet_le h2 h3)
  have hf : Measurable (fun p : Vel × Vel =>
      ENNReal.ofReal (Wstar t x p.1 * Wstar t x p.2 * (D p.2 / D v + 1) ^ 8)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine ((hW.comp measurable_fst).mul (hW.comp measurable_snd)).mul ?_
    exact (((D_continuous.measurable.comp measurable_snd).div_const _).add
      measurable_const).pow_const _
  exact hf.indicator hs

/-- The plane integral in Carleman's representation of the far count, for the
slower offset `z ≠ 0`: the faster velocity `v + y` satisfies
`⟨v + y⟩ ≥ max(3⟨v⟩, |z|/3)`, so the plane estimate for `W_*` applies. -/
private theorem distantCount_inner {S Cpl : ℝ} (hpl : ∀ t ∈ Icc (0 : ℝ) S, ∀ (x p : Vel) (r : ℝ),
      0 < r → ∀ L : Submodule ℝ Vel, Module.finrank ℝ L = 2 →
        ∫⁻ y : L, jetEstFastStar t x r (p + y) ≤ ENNReal.ofReal (Cpl * r ^ (-(7 / 3 : ℝ))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) (x v z : Vel) (hz : z ≠ 0) :
    (∫⁻ y : (Submodule.span ℝ {z})ᗮ, distantCountF t x v (v + y) (v + z) /
        ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
      ENNReal.ofReal (1 / ‖z‖) *
        ENNReal.ofReal (Wstar t x (v + z) * (D (v + z) / D v + 1) ^ 8) *
          ENNReal.ofReal (Cpl * max (3 * bracket v) (‖z‖ / 3) ^ (-(7 / 3 : ℝ))) := by
  have : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ha : 1 ≤ bracket v := countTail_one_le_br v
  have hr0 : 0 < max (3 * bracket v) (‖z‖ / 3) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hDv : 0 < D v := by linarith [one_le_D v]
  have hq0 : 0 ≤ D (v + z) / D v := div_nonneg (by linarith [one_le_D (v + z)]) hDv.le
  have hM : 0 ≤ Wstar t x (v + z) * (D (v + z) / D v + 1) ^ 8 :=
    mul_nonneg (countTail_Wstar_nonneg t x _) (pow_nonneg (by linarith) _)
  calc _ ≤ ∫⁻ y : (Submodule.span ℝ {z})ᗮ, ENNReal.ofReal (1 / ‖z‖) *
          ENNReal.ofReal (Wstar t x (v + z) * (D (v + z) / D v + 1) ^ 8) *
            jetEstFastStar t x (max (3 * bracket v) (‖z‖ / 3)) (v + y) := by
        refine lintegral_mono fun y => ?_
        have hsq : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2) :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
        have hdiv : distantCountF t x v (v + y) (v + z) /
            ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) ≤
            distantCountF t x v (v + y) (v + z) * ENNReal.ofReal (1 / ‖z‖) := by
          rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos hz0]
          exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hsq)) _
        refine hdiv.trans ?_
        rw [mul_comm, mul_assoc]
        refine mul_le_mul_right ?_ _
        unfold distantCountF
        by_cases hmem : (v + (y : Vel), v + z) ∈
            {p : Vel × Vel | 64 * bracket v ^ 2 ≤ ‖p.1 - v‖ ^ 2 + ‖p.2 - v‖ ^ 2 ∧
              ‖p.2 - v‖ ^ 2 ≤ 3 * ‖p.1 - v‖ ^ 2}
        · rw [indicator_of_mem hmem]
          obtain ⟨h1, h2⟩ := hmem
          simp only [add_sub_cancel_left] at h1 h2
          have hny0 : 0 ≤ ‖(y : Vel)‖ := norm_nonneg _
          have hy4 : 4 * bracket v ≤ ‖(y : Vel)‖ := by nlinarith
          have hzy : ‖z‖ ≤ 2 * ‖(y : Vel)‖ := by nlinarith [norm_nonneg z]
          have hvy : ‖(y : Vel)‖ - bracket v ≤ bracket (v + (y : Vel)) := by
            have e1 : ‖(y : Vel)‖ ≤ ‖v + (y : Vel)‖ + ‖v‖ := by
              calc ‖(y : Vel)‖ = ‖(v + (y : Vel)) - v‖ := by rw [add_sub_cancel_left]
                _ ≤ _ := norm_sub_le _ _
            linarith [countTail_norm_le_br (v + (y : Vel)), countTail_norm_le_br v]
          have hrb : max (3 * bracket v) (‖z‖ / 3) ≤ bracket (v + (y : Vel)) :=
            max_le (by linarith) (by linarith)
          unfold jetEstFastStar
          rw [indicator_of_mem (show v + (y : Vel) ∈
              {u : Vel | max (3 * bracket v) (‖z‖ / 3) ≤ bracket u} from hrb),
            ← ENNReal.ofReal_mul hM]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
        · rw [indicator_of_notMem hmem]; exact bot_le
    _ = ENNReal.ofReal (1 / ‖z‖) *
          ENNReal.ofReal (Wstar t x (v + z) * (D (v + z) / D v + 1) ^ 8) *
            ∫⁻ y : (Submodule.span ℝ {z})ᗮ,
              jetEstFastStar t x (max (3 * bracket v) (‖z‖ / 3)) (v + y) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    _ ≤ _ := mul_le_mul_right
        (hpl t ht x v _ hr0 _ (Submodule.finrank_orthogonal_span_singleton hz)) _

/-- The tail-moment integrand of the far count: `W_*(u) ⟨u⟩^{7/6}` on `⟨u⟩ ≥ ⟨v⟩`. -/
private def distantCountG (t : ℝ) (x v u : Vel) : ℝ :=
  if bracket v ≤ bracket u then Wstar t x u * bracket u ^ (7 / 6 : ℝ) else 0

/-- The outer Carleman integrand of the far count, bounded pointwise by a
potential, a density and a tail-moment term (`distantCount_pointwise`). -/
private theorem distantCount_outer {Cpl : ℝ} (hCpl : 0 ≤ Cpl) (t : ℝ) (x v z : Vel) {I : ℝ≥0∞}
    (hI : z ≠ 0 → I ≤ ENNReal.ofReal (1 / ‖z‖) *
        ENNReal.ofReal (Wstar t x (v + z) * (D (v + z) / D v + 1) ^ 8) *
          ENNReal.ofReal (Cpl * max (3 * bracket v) (‖z‖ / 3) ^ (-(7 / 3 : ℝ)))) :
    ENNReal.ofReal (1 / (Real.pi * ‖z‖)) * I ≤
      ENNReal.ofReal (Cpl / Real.pi) *
        (ENNReal.ofReal (91 ^ 8 * bracket v ^ (-(7 / 3 : ℝ))) *
            ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) +
          ENNReal.ofReal (2 ^ 8 * 3 ^ (7 / 3 : ℝ) * bracket v ^ (-(13 / 3 : ℝ))) *
            ENNReal.ofReal (W t x (v + z)) +
          ENNReal.ofReal (2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) *
            bracket v ^ (-(11 / 2 : ℝ))) * ENNReal.ofReal (distantCountG t x v (v + z))) := by
  by_cases hz : z = 0
  · simp [hz]
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ha : 1 ≤ bracket v := countTail_one_le_br v
  have hWa := countTail_Wstar_nonneg t x (v + z)
  have hWle : Wstar t x (v + z) ≤ W t x (v + z) := by
    unfold Wstar W
    refine add_le_add le_rfl ?_
    unfold Pstar P δ
    exact Real.rpow_le_rpow_of_exponent_le (countTail_one_le_br _) (by norm_num)
  have hWf : 0 ≤ W t x (v + z) := hWa.trans hWle
  have hG0 : 0 ≤ distantCountG t x v (v + z) := by
    unfold distantCountG; split_ifs
    · exact mul_nonneg hWa (Real.rpow_nonneg (bracket_pos _).le _)
    · exact le_rfl
  have hDv : 0 < D v := by linarith [one_le_D v]
  have hq0 : 0 ≤ D (v + z) / D v := div_nonneg (by linarith [one_le_D (v + z)]) hDv.le
  have hM : 0 ≤ Wstar t x (v + z) * (D (v + z) / D v + 1) ^ 8 :=
    mul_nonneg hWa (pow_nonneg (by linarith) _)
  have hr0 : 0 < max (3 * bracket v) (‖z‖ / 3) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrp : 0 ≤ Cpl * max (3 * bracket v) (‖z‖ / 3) ^ (-(7 / 3 : ℝ)) := by positivity
  have hk : 0 ≤ Cpl / Real.pi := by positivity
  have hc1 : 0 ≤ 91 ^ 8 * bracket v ^ (-(7 / 3 : ℝ)) := by positivity
  have hc2 : 0 ≤ 2 ^ 8 * 3 ^ (7 / 3 : ℝ) * bracket v ^ (-(13 / 3 : ℝ)) := by positivity
  have hc3 : 0 ≤ 2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * bracket v ^ (-(11 / 2 : ℝ)) := by
    positivity
  refine (mul_le_mul_right (hI hz) _).trans ?_
  rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / ‖z‖ by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (show (0 : ℝ) ≤ 1 / ‖z‖ by positivity) hM),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (Real.pi * ‖z‖) by positivity),
    ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc3,
    ← ENNReal.ofReal_add (mul_nonneg hc1 (div_nonneg hWf (sq_nonneg _))) (mul_nonneg hc2 hWf),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc3 hG0), ← ENNReal.ofReal_mul hk]
  apply ENNReal.ofReal_le_ofReal
  have hpw := distantCount_pointwise (v := v) hz hWa hWle
  calc 1 / (Real.pi * ‖z‖) * (1 / ‖z‖ *
        (Wstar t x (v + z) * (D (v + z) / D v + 1) ^ 8) *
          (Cpl * max (3 * bracket v) (‖z‖ / 3) ^ (-(7 / 3 : ℝ))))
      = Cpl / Real.pi * (Wstar t x (v + z) * (D (v + z) / D v + 1) ^ 8 *
          max (3 * bracket v) (‖z‖ / 3) ^ (-(7 / 3 : ℝ)) / ‖z‖ ^ 2) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpw hk

/-- The final bookkeeping of the far count: the three contributions are
`≲ ⟨v⟩^{-13/3}`, `≲ ⟨v⟩^{-13/3}` and `≲ ⟨v⟩^{-17/3}`. -/
private theorem distantCount_final {Cpl C2 Cd Cm KS : ℝ} (hCpl : 0 ≤ Cpl) (hC2 : 0 ≤ C2)
    (hCd : 0 ≤ Cd) (hCm : 0 ≤ Cm) (hKS : 0 ≤ KS) {v : Vel} (ha : 1 ≤ bracket v) :
    ENNReal.ofReal (Cpl / Real.pi) *
        (ENNReal.ofReal (91 ^ 8 * bracket v ^ (-(7 / 3 : ℝ))) *
            ENNReal.ofReal (C2 * KS / bracket v ^ 2) +
          ENNReal.ofReal (2 ^ 8 * 3 ^ (7 / 3 : ℝ) * bracket v ^ (-(13 / 3 : ℝ))) *
            ENNReal.ofReal (Cd * KS) +
          ENNReal.ofReal (2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) *
            bracket v ^ (-(11 / 2 : ℝ))) * ENNReal.ofReal (Cm * bracket v ^ (-(1 / 6 : ℝ)))) ≤
      ENNReal.ofReal (Cpl / Real.pi * (91 ^ 8 * (C2 * KS) + 2 ^ 8 * 3 ^ (7 / 3 : ℝ) * (Cd * KS) +
        2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * Cm) * Pstar v) := by
  set a := bracket v with ha_def
  have ha0 : 0 < a := by linarith
  have hk : 0 ≤ Cpl / Real.pi := by positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hk]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : 91 ^ 8 * a ^ (-(7 / 3 : ℝ)) * (C2 * KS / a ^ 2) = 91 ^ 8 * (C2 * KS) * Pstar v := by
    unfold Pstar; rw [← ha_def]
    rw [show (-(13 / 3 : ℝ)) = -(7 / 3) + (-2 : ℝ) by norm_num, Real.rpow_add ha0,
      Real.rpow_neg ha0.le (2 : ℝ), Real.rpow_two]
    field_simp
  have e2 : 2 ^ 8 * 3 ^ (7 / 3 : ℝ) * a ^ (-(13 / 3 : ℝ)) * (Cd * KS) =
      2 ^ 8 * 3 ^ (7 / 3 : ℝ) * (Cd * KS) * Pstar v := by
    unfold Pstar; rw [← ha_def]; ring
  have e3 : 2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * a ^ (-(11 / 2 : ℝ)) *
      (Cm * a ^ (-(1 / 6 : ℝ))) ≤ 2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * Cm * Pstar v := by
    unfold Pstar; rw [← ha_def]
    have : a ^ (-(11 / 2 : ℝ)) * a ^ (-(1 / 6 : ℝ)) ≤ a ^ (-(13 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha0]
      exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
    calc 2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * a ^ (-(11 / 2 : ℝ)) *
          (Cm * a ^ (-(1 / 6 : ℝ)))
        = 2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * Cm *
            (a ^ (-(11 / 2 : ℝ)) * a ^ (-(1 / 6 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left e3 hk
  nlinarith

/-- The counting estimate for the far part, uniformly in `v`:
`∫ W_*(v') W_*(w') (D(w')/D(v) + 1)⁸ ≲_S P_*(v)` over `|q| ≥ 8⟨v⟩`,
`|w' - v|² ≤ 3|v' - v|²`.
Proof (§3.2): exchange the outgoing velocities (`lintegral_collision_swap`)
and use Carleman (`carleman`) with the slower offset `z = w' - v` as outer
variable and the faster `y` on the plane `z^⊥`; the kernel is
`≤ 1/(π |z|²)`. On the region `|y| ≥ 4⟨v⟩` and `|y| ≥ |z|/2`, so
`⟨v + y⟩ ≥ 3|y|/4 ≥ r := max(3⟨v⟩, |z|/3)` and the plane integral of
`W_*` is `≤ C r^{-7/3}` (`jetEst_plane_fast_star`). The outer integrand is split
pointwise (`distantCount_pointwise`): for `|z| ≤ ⟨v⟩` the potential estimate gives
`⟨v⟩^{-7/3} ⟨v⟩^{-2}`; for `⟨v + z⟩ < ⟨v⟩ < |z|` the density estimate gives
`⟨v⟩^{-13/3}`; for `⟨v⟩ ≤ ⟨v + z⟩`, `⟨v⟩ < |z|`, the weight
`(D(u)/D(v))⁸ ≲ (⟨u⟩/⟨v⟩)^{11/2}` and the tail moment (`countTail_moment`) give
`⟨v⟩^{-11/2} ⟨v⟩^{-1/6}`. -/
theorem distant_count : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ x v : Vel,
    ∫⁻ p, distantCountF t x v (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure ≤
      ENNReal.ofReal (C * Pstar v) := by
  intro S hS
  obtain ⟨Cpl, hCpl, hpl⟩ := jetEst_plane_fast_star S hS
  obtain ⟨Cm, hCm, hmom⟩ := countTail_moment S hS
  obtain ⟨C2, hC2, hpot⟩ := potential_estimate
  obtain ⟨Cd, hCd, hden⟩ := density_estimate
  have hKS : 0 ≤ (1 - S) ^ (-(1 / 3 : ℝ)) := by positivity
  have hk : 0 ≤ Cpl / Real.pi := by positivity
  refine ⟨Cpl / Real.pi * (91 ^ 8 * (C2 * (1 - S) ^ (-(1 / 3 : ℝ))) +
    2 ^ 8 * 3 ^ (7 / 3 : ℝ) * (Cd * (1 - S) ^ (-(1 / 3 : ℝ))) +
    2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * Cm), by positivity, ?_⟩
  intro t ht x v
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  have ht1 : t ≠ 1 := by linarith [ht.2]
  have hKt : K t ≤ (1 - S) ^ (-(1 / 3 : ℝ)) := by
    unfold K
    have h1 : 1 - S ≤ |1 - t| := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
  have ha : 1 ≤ bracket v := countTail_one_le_br v
  have hF' : Measurable (Function.uncurry (fun p q : Vel => distantCountF t x v q p)) := by
    have e : Function.uncurry (fun p q : Vel => distantCountF t x v q p) =
        Function.uncurry (distantCountF t x v) ∘ Prod.swap := by
      funext ⟨p, q⟩; rfl
    rw [e]
    exact (distantCountF_measurable t x v).comp measurable_swap
  have hWm := W_slice_measurable t x
  have hm1 : Measurable fun z : Vel =>
      ENNReal.ofReal (91 ^ 8 * bracket v ^ (-(7 / 3 : ℝ))) *
        ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((hWm.comp (measurable_const.add measurable_id)).div (measurable_norm.pow_const 2)))
  have hm2 : Measurable fun z : Vel =>
      ENNReal.ofReal (2 ^ 8 * 3 ^ (7 / 3 : ℝ) * bracket v ^ (-(13 / 3 : ℝ))) *
        ENNReal.ofReal (W t x (v + z)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (hWm.comp (measurable_const.add measurable_id)))
  have hm12 : Measurable fun z : Vel =>
      ENNReal.ofReal (91 ^ 8 * bracket v ^ (-(7 / 3 : ℝ))) *
          ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) +
        ENNReal.ofReal (2 ^ 8 * 3 ^ (7 / 3 : ℝ) * bracket v ^ (-(13 / 3 : ℝ))) *
          ENNReal.ofReal (W t x (v + z)) := hm1.add hm2
  have hpotS : ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (C2 * (1 - S) ^ (-(1 / 3 : ℝ)) / bracket v ^ 2) :=
    (hpot t ht2 ht1 x v).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKt hC2.le) (sq_nonneg _)))
  have hdenS : ∫⁻ z, ENNReal.ofReal (W t x (v + z)) ≤
      ENNReal.ofReal (Cd * (1 - S) ^ (-(1 / 3 : ℝ))) := by
    rw [lintegral_add_left_eq_self (fun u => ENNReal.ofReal (W t x u)) v]
    exact (hden t ht2 ht1 x).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKt hCd.le))
  have hmomS : ∫⁻ z, ENNReal.ofReal (distantCountG t x v (v + z)) ≤
      ENNReal.ofReal (Cm * bracket v ^ (-(1 / 6 : ℝ))) := by
    rw [lintegral_add_left_eq_self (fun u => ENNReal.ofReal (distantCountG t x v u)) v]
    refine le_trans (le_of_eq (lintegral_congr fun u => ?_)) (hmom t ht x (bracket v) ha)
    unfold distantCountG
    by_cases hc : bracket v ≤ bracket u
    · simp only [hc, ↓reduceIte]
      rw [indicator_of_mem (show u ∈ {u : Vel | bracket v ≤ bracket u} from hc)]
    · simp only [hc, ↓reduceIte, ENNReal.ofReal_zero]
      rw [indicator_of_notMem (show u ∉ {u : Vel | bracket v ≤ bracket u} from hc)]
  calc _ = ∫⁻ p, distantCountF t x v (postW v p.1 p.2.val) (postV v p.1 p.2.val)
          ∂collisionMeasure := lintegral_collision_swap v _
    _ = ∫⁻ z, ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
          ∫⁻ y : (Submodule.span ℝ {z})ᗮ, distantCountF t x v (v + (y : Vel)) (v + z) /
            ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) :=
        carleman v hF'
    _ ≤ ∫⁻ z, ENNReal.ofReal (Cpl / Real.pi) *
          (ENNReal.ofReal (91 ^ 8 * bracket v ^ (-(7 / 3 : ℝ))) *
              ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) +
            ENNReal.ofReal (2 ^ 8 * 3 ^ (7 / 3 : ℝ) * bracket v ^ (-(13 / 3 : ℝ))) *
              ENNReal.ofReal (W t x (v + z)) +
            ENNReal.ofReal (2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) *
              bracket v ^ (-(11 / 2 : ℝ))) * ENNReal.ofReal (distantCountG t x v (v + z))) :=
        lintegral_mono fun z => distantCount_outer hCpl.le t x v z (distantCount_inner hpl ht x v z)
    _ = ENNReal.ofReal (Cpl / Real.pi) *
          (ENNReal.ofReal (91 ^ 8 * bracket v ^ (-(7 / 3 : ℝ))) *
              (∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2)) +
            ENNReal.ofReal (2 ^ 8 * 3 ^ (7 / 3 : ℝ) * bracket v ^ (-(13 / 3 : ℝ))) *
              (∫⁻ z, ENNReal.ofReal (W t x (v + z))) +
            ENNReal.ofReal (2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) *
              bracket v ^ (-(11 / 2 : ℝ))) * ∫⁻ z, ENNReal.ofReal (distantCountG t x v (v + z))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm12,
          lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (Cpl / Real.pi) *
          (ENNReal.ofReal (91 ^ 8 * bracket v ^ (-(7 / 3 : ℝ))) *
              ENNReal.ofReal (C2 * (1 - S) ^ (-(1 / 3 : ℝ)) / bracket v ^ 2) +
            ENNReal.ofReal (2 ^ 8 * 3 ^ (7 / 3 : ℝ) * bracket v ^ (-(13 / 3 : ℝ))) *
              ENNReal.ofReal (Cd * (1 - S) ^ (-(1 / 3 : ℝ))) +
            ENNReal.ofReal (2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) *
              bracket v ^ (-(11 / 2 : ℝ))) * ENNReal.ofReal (Cm * bracket v ^ (-(1 / 6 : ℝ)))) :=
        mul_le_mul_right (add_le_add (add_le_add (mul_le_mul_right hpotS _)
          (mul_le_mul_right hdenS _)) (mul_le_mul_right hmomS _)) _
    _ ≤ _ := distantCount_final hCpl.le hC2.le hCd.le hCm.le hKS ha

end BoltzmannBlowup.Torus
