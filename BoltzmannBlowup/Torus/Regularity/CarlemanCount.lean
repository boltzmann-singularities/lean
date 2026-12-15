module

public import BoltzmannBlowup.Torus.Regularity.PlaneStar
public import BoltzmannBlowup.Torus.Regularity.OrderZero
public import BoltzmannBlowup.Torus.Regularity.TailCounting

/-!
# The counting tail for the derivative estimate of the distant gain (§3.2, `eq:dergain`)

The weighted collision integral that dominates the phase derivatives of the
distant part of the gain (`gainReg_core_cauchy`): the faster outgoing velocity `a`
carries the weight `W_*(a)` only (it is differentiated along the free flow),
the slower one `b`, with `|b - v|² ≤ 3|a - v|²`, carries `W_*(b) (2D(b)+1)⁸`.
Over `|a| ≥ L` the integral is `O(L^{-1/6})` for bounded `v`
(`carleman_count_tail`): the plane estimate `eq:plane` (2.4) for `W_*` gives
`∫_{(a-v)^⊥} W_*(v+y) D(v+y)⁸ ≲ |a - v|^{19/6}` and the shell masses of `W_*`
give `∫_{|a| ≥ L} |a|^{-2+19/6} W_*(a) ≲ L^{-1/6}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The counting integrand: for outgoing velocities `(a, b)` with `|a| ≥ L`
and `|b - v|² ≤ 3|a - v|²`, the product `W_*(a) W_*(b) (2D(b)+1)⁸`. -/
def carlemanCountF (t : ℝ) (x v : Vel) (L : ℝ) (a b : Vel) : ℝ≥0∞ :=
  {p : Vel × Vel | L ≤ ‖p.1‖ ∧ ‖p.2 - v‖ ^ 2 ≤ 3 * ‖p.1 - v‖ ^ 2}.indicator
    (fun p => ENNReal.ofReal (Wstar t x p.1 * Wstar t x p.2 * (2 * D p.2 + 1) ^ 8)) (a, b)

/-- The counting integrand is measurable. -/
theorem carlemanCountF_measurable (t : ℝ) (x v : Vel) (L : ℝ) :
    Measurable (Function.uncurry (carlemanCountF t x v L)) := by
  have hW := jetEst_Wstar_slice_measurable t x
  have hs : MeasurableSet {p : Vel × Vel | L ≤ ‖p.1‖ ∧ ‖p.2 - v‖ ^ 2 ≤ 3 * ‖p.1 - v‖ ^ 2} := by
    have h1 : Measurable (fun p : Vel × Vel => ‖p.1‖) := by fun_prop
    have h2 : Measurable (fun p : Vel × Vel => ‖p.2 - v‖ ^ 2) := by fun_prop
    have h3 : Measurable (fun p : Vel × Vel => 3 * ‖p.1 - v‖ ^ 2) := by fun_prop
    exact (measurableSet_le measurable_const h1).inter (measurableSet_le h2 h3)
  have hf : Measurable (fun p : Vel × Vel =>
      ENNReal.ofReal (Wstar t x p.1 * Wstar t x p.2 * (2 * D p.2 + 1) ^ 8)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine ((hW.comp measurable_fst).mul (hW.comp measurable_snd)).mul ?_
    exact ((measurable_const.mul (D_continuous.measurable.comp measurable_snd)).add
      measurable_const).pow_const _
  exact hf.indicator hs

private theorem countTail_div_le {X : ℝ≥0∞} {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : z ≤ s) :
    X / ENNReal.ofReal s ≤ X * ENNReal.ofReal (1 / z) := by
  rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos hz]
  exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs)) X

/-- The pointwise integrand bound on the slow plane: for `|y|² ≤ 3|z|²`,
`(2D(v+y)+1)⁸ ≤ c (1 + ρ + 2|z|)^{19/6} ⟨v+y⟩^{9/4}`. -/
private theorem countTail_slow_weight {c ρ : ℝ} (hwt : ∀ u : Vel,
    (2 * D u + 1) ^ 8 ≤ c * bracket u ^ (65 / 12 : ℝ)) (hc : 0 ≤ c) {v z y : Vel}
    (hv : ‖v‖ ≤ ρ) (hyz : ‖y‖ ^ 2 ≤ 3 * ‖z‖ ^ 2) :
    (2 * D (v + y) + 1) ^ 8 ≤
      c * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ) * bracket (v + y) ^ (9 / 4 : ℝ) := by
  have hb0 : 0 < bracket (v + y) := bracket_pos _
  have hy : ‖y‖ ≤ 2 * ‖z‖ := by nlinarith [norm_nonneg y, norm_nonneg z]
  have hbM : bracket (v + y) ≤ 1 + ρ + 2 * ‖z‖ := by
    have := countTail_br_le (v + y)
    have := norm_add_le v y
    linarith
  have hsplit : bracket (v + y) ^ (65 / 12 : ℝ) =
      bracket (v + y) ^ (19 / 6 : ℝ) * bracket (v + y) ^ (9 / 4 : ℝ) := by
    rw [← Real.rpow_add hb0]; norm_num
  calc _ ≤ c * bracket (v + y) ^ (65 / 12 : ℝ) := hwt _
    _ = c * bracket (v + y) ^ (19 / 6 : ℝ) * bracket (v + y) ^ (9 / 4 : ℝ) := by
        rw [hsplit]; ring
    _ ≤ _ := by gcongr

/-- The splitting of the fast weight: near `z = 0` the integrand is bounded by the
potential `W_*(v+z)/|z|²` (and vanishes unless `L ≤ ρ + 1`), far from it by
`W_*(v+z) ⟨v+z⟩^{7/6}`. -/
private theorem countTail_split {ρ L Wa : ℝ} {v z : Vel} (hρ : 0 ≤ ρ) (hv : ‖v‖ ≤ ρ)
    (hz : 0 < ‖z‖) (hL : L ≤ ‖v + z‖) (hW : 0 ≤ Wa) :
    Wa * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ) / ‖z‖ ^ 2 ≤
      (if L ≤ ρ + 1 then (3 + ρ) ^ (19 / 6 : ℝ) else 0) * (Wa / ‖z‖ ^ 2) +
        (3 + ρ) ^ (19 / 6 : ℝ) * (1 + ρ) ^ (7 / 6 : ℝ) *
          (Wa * bracket (v + z) ^ (7 / 6 : ℝ)) := by
  have hA1 : 0 ≤ (if L ≤ ρ + 1 then (3 + ρ) ^ (19 / 6 : ℝ) else 0) := by
    split_ifs <;> positivity
  have hb := countTail_norm_le_br (v + z)
  have hb1 := countTail_one_le_br (v + z)
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · have hLρ : L ≤ ρ + 1 := by
      have := norm_add_le v z
      linarith
    simp only [hLρ, ↓reduceIte]
    have hM : (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ) ≤ (3 + ρ) ^ (19 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    calc _ = (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ) * (Wa / ‖z‖ ^ 2) := by ring
      _ ≤ (3 + ρ) ^ (19 / 6 : ℝ) * (Wa / ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hM : (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ) ≤
        (3 + ρ) ^ (19 / 6 : ℝ) * (‖z‖ ^ (7 / 6 : ℝ) * ‖z‖ ^ 2) := by
      have h2 : ‖z‖ ^ (7 / 6 : ℝ) * ‖z‖ ^ 2 = ‖z‖ ^ (19 / 6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hz]; norm_num
      rw [h2, ← Real.mul_rpow (by positivity) hz.le]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
    have hzb : ‖z‖ ≤ (1 + ρ) * bracket (v + z) := by
      have : ‖z‖ ≤ ‖v + z‖ + ‖v‖ := by
        calc ‖z‖ = ‖(v + z) - v‖ := by rw [add_sub_cancel_left]
          _ ≤ _ := norm_sub_le _ _
      nlinarith
    have hz76 : ‖z‖ ^ (7 / 6 : ℝ) ≤ (1 + ρ) ^ (7 / 6 : ℝ) * bracket (v + z) ^ (7 / 6 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow hz.le hzb (by norm_num)
    calc _ ≤ Wa * ((3 + ρ) ^ (19 / 6 : ℝ) * (‖z‖ ^ (7 / 6 : ℝ) * ‖z‖ ^ 2)) / ‖z‖ ^ 2 := by
          gcongr
      _ = Wa * (3 + ρ) ^ (19 / 6 : ℝ) * ‖z‖ ^ (7 / 6 : ℝ) := by
          field_simp
      _ ≤ Wa * (3 + ρ) ^ (19 / 6 : ℝ) *
          ((1 + ρ) ^ (7 / 6 : ℝ) * bracket (v + z) ^ (7 / 6 : ℝ)) := by gcongr
      _ = (3 + ρ) ^ (19 / 6 : ℝ) * (1 + ρ) ^ (7 / 6 : ℝ) *
          (Wa * bracket (v + z) ^ (7 / 6 : ℝ)) := by ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hA1 (by positivity))

/-- The counting tail of §3.2. For `S < 1` and bounded `v`, the
collision integral of `carlemanCountF` over `|v'| ≥ L` is `O(L^{-1/6})`,
uniformly in `t ∈ [0, S]` and `x`. Proof: Carleman's representation
(`carleman`), `1/(π|z| √(|z|²+|y|²)) ≤ 1/(π|z|²)`; on the plane `y ∈ z^⊥`,
`|y| ≤ √3|z|`, the weight `(2D(v+y)+1)⁸ ≲ ⟨v+y⟩^{65/12}` is at most
`(1+ρ+2|z|)^{19/6} ⟨v+y⟩^{9/4}` and the plane integral of `W_* ⟨·⟩^{9/4}` is
bounded (`countTail_plane_weight`, from `planeStar_plane` over dyadic shells); for
`|z| ≤ 1` the potential estimate bounds `∫ W_*(v+z)/|z|²` (and this part
vanishes unless `L ≤ ρ+1`), for `|z| > 1` the remaining
`∫_{⟨a⟩ ≥ L} W_*(a) ⟨a⟩^{7/6} ≲ L^{-1/6}` by the shell masses `≲ R^{-4/3}`
(`countTail_moment`). -/
theorem carleman_count_tail : ∀ S < 1, ∀ ρ₁ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) S,
    ∀ x v : Vel, ‖v‖ ≤ ρ₁ → ∀ L : ℝ, 1 ≤ L →
      ∫⁻ p, carlemanCountF t x v L (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure ≤
        ENNReal.ofReal (C * L ^ (-(1 / 6 : ℝ))) := by
  intro S hS ρ₁
  obtain ⟨cD, hcD, hwt⟩ := countTail_weight
  obtain ⟨Cpl, hCpl, hpl⟩ := countTail_plane_weight S hS
  obtain ⟨Cm, hCm, hmom⟩ := countTail_moment S hS
  obtain ⟨C2, hC2, hpot⟩ := potential_estimate
  set ρ := max ρ₁ 0 with hρ_def
  have hρ : 0 ≤ ρ := le_max_right _ _
  set KS := (1 - S) ^ (-(1 / 3 : ℝ)) with hKS_def
  have hKS : 0 ≤ KS := by positivity
  set k := cD * Cpl / Real.pi with hk_def
  have hk : 0 ≤ k := by positivity
  set A2 := (3 + ρ) ^ (19 / 6 : ℝ) * (1 + ρ) ^ (7 / 6 : ℝ) with hA2_def
  have hA2 : 0 ≤ A2 := by positivity
  refine ⟨k * ((3 + ρ) ^ (19 / 6 : ℝ) * (ρ + 1) ^ (1 / 6 : ℝ) * (C2 * KS) + A2 * Cm),
    by positivity, ?_⟩
  intro t ht x v hv L hL
  have hvρ : ‖v‖ ≤ ρ := hv.trans (le_max_left _ _)
  have : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  have ht1 : t ≠ 1 := by linarith [ht.2]
  have hKt : K t ≤ KS := by
    unfold K
    have h1 : 1 - S ≤ |1 - t| := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
  have hK := K_nonneg t
  set A1 : ℝ := if L ≤ ρ + 1 then (3 + ρ) ^ (19 / 6 : ℝ) else 0 with hA1_def
  have hA1 : 0 ≤ A1 := by rw [hA1_def]; split_ifs <;> positivity
  set g2 : Vel → ℝ≥0∞ := fun u => {u : Vel | L ≤ bracket u}.indicator
    (fun u => ENNReal.ofReal (Wstar t x u * bracket u ^ (7 / 6 : ℝ))) u with hg2_def
  have hinner (z : Vel) (hz : z ≠ 0) :
      (∫⁻ y : (Submodule.span ℝ {z})ᗮ, carlemanCountF t x v L (v + z) (v + y) /
          ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
        ENNReal.ofReal (1 / ‖z‖) *
          ENNReal.ofReal (Wstar t x (v + z) * (cD * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ))) *
            ENNReal.ofReal Cpl := by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hWa : 0 ≤ Wstar t x (v + z) * (cD * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ)) :=
      mul_nonneg (countTail_Wstar_nonneg t x _) (by positivity)
    calc _ ≤ ∫⁻ y : (Submodule.span ℝ {z})ᗮ, ENNReal.ofReal (1 / ‖z‖) *
            ENNReal.ofReal (Wstar t x (v + z) * (cD * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ))) *
              ENNReal.ofReal (Wstar t x (v + y) * bracket (v + y) ^ (9 / 4 : ℝ)) := by
          refine lintegral_mono fun y => ?_
          have hsq : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
          refine (countTail_div_le hz0 hsq).trans ?_
          rw [mul_comm, mul_assoc]
          gcongr
          unfold carlemanCountF
          by_cases hmem : (v + z, v + (y : Vel)) ∈
              {p : Vel × Vel | L ≤ ‖p.1‖ ∧ ‖p.2 - v‖ ^ 2 ≤ 3 * ‖p.1 - v‖ ^ 2}
          · rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul hWa]
            apply ENNReal.ofReal_le_ofReal
            obtain ⟨_, hyz⟩ := hmem
            simp only [add_sub_cancel_left] at hyz
            have hw := countTail_slow_weight hwt hcD.le hvρ hyz
            have hWa' := countTail_Wstar_nonneg t x (v + z)
            have hWb' := countTail_Wstar_nonneg t x (v + (y : Vel))
            calc Wstar t x (v + z) * Wstar t x (v + y) * (2 * D (v + y) + 1) ^ 8
                ≤ Wstar t x (v + z) * Wstar t x (v + y) *
                    (cD * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ) * bracket (v + y) ^ (9 / 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hw (mul_nonneg hWa' hWb')
              _ = _ := by ring
          · rw [indicator_of_notMem hmem]; exact bot_le
      _ = ENNReal.ofReal (1 / ‖z‖) *
            ENNReal.ofReal (Wstar t x (v + z) * (cD * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ))) *
              ∫⁻ y : (Submodule.span ℝ {z})ᗮ,
                ENNReal.ofReal (Wstar t x (v + y) * bracket (v + y) ^ (9 / 4 : ℝ)) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := by
          gcongr
          exact hpl t ht x v _ (Submodule.finrank_orthogonal_span_singleton hz)
  have houter (z : Vel) :
      ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
        (∫⁻ y : (Submodule.span ℝ {z})ᗮ, carlemanCountF t x v L (v + z) (v + y) /
          ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
        ENNReal.ofReal k * (ENNReal.ofReal A1 * ENNReal.ofReal (Wstar t x (v + z) / ‖z‖ ^ 2) +
          ENNReal.ofReal A2 * g2 (v + z)) := by
    by_cases hz : z = 0
    · simp [hz]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    by_cases hLz : L ≤ ‖v + z‖
    swap
    · have h0 : ∀ y : (Submodule.span ℝ {z})ᗮ, carlemanCountF t x v L (v + z) (v + y) = 0 :=
        fun y => by
          unfold carlemanCountF
          rw [indicator_of_notMem]
          rintro ⟨h1, -⟩
          exact hLz h1
      simp [h0]
    have hWa := countTail_Wstar_nonneg t x (v + z)
    have hg2 : g2 (v + z) =
        ENNReal.ofReal (Wstar t x (v + z) * bracket (v + z) ^ (7 / 6 : ℝ)) := by
      simp only [hg2_def]
      rw [indicator_of_mem (show v + z ∈ {u : Vel | L ≤ bracket u} from
        hLz.trans (countTail_norm_le_br _))]
    refine (mul_le_mul_right (hinner z hz) _).trans ?_
    have hb76 : 0 ≤ bracket (v + z) ^ (7 / 6 : ℝ) := Real.rpow_nonneg (bracket_pos _).le _
    have hWM : 0 ≤ Wstar t x (v + z) * (cD * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ)) :=
      mul_nonneg hWa (by positivity)
    rw [hg2, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / ‖z‖ by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (show (0 : ℝ) ≤ 1 / ‖z‖ by positivity) hWM),
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (Real.pi * ‖z‖) by positivity),
      ← ENNReal.ofReal_mul hA1, ← ENNReal.ofReal_mul hA2,
      ← ENNReal.ofReal_add (mul_nonneg hA1 (div_nonneg hWa (sq_nonneg _)))
        (mul_nonneg hA2 (mul_nonneg hWa hb76)),
      ← ENNReal.ofReal_mul hk]
    apply ENNReal.ofReal_le_ofReal
    have hsp := countTail_split (L := L) (Wa := Wstar t x (v + z)) hρ hvρ hz0 hLz hWa
    calc 1 / (Real.pi * ‖z‖) * (1 / ‖z‖ *
          (Wstar t x (v + z) * (cD * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ))) * Cpl)
        = k * (Wstar t x (v + z) * (1 + ρ + 2 * ‖z‖) ^ (19 / 6 : ℝ) / ‖z‖ ^ 2) := by
          rw [hk_def]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsp hk
  have hm1 : Measurable fun z : Vel =>
      ENNReal.ofReal A1 * ENNReal.ofReal (Wstar t x (v + z) / ‖z‖ ^ 2) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (((jetEst_Wstar_slice_measurable t x).comp (measurable_const.add measurable_id)).div
        (measurable_norm.pow_const 2)))
  have hpotS : ∫⁻ z, ENNReal.ofReal (Wstar t x (v + z) / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (C2 * KS) := by
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) := by
          refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          unfold Wstar W
          refine add_le_add le_rfl ?_
          unfold Pstar P δ
          exact Real.rpow_le_rpow_of_exponent_le (countTail_one_le_br _) (by norm_num)
      _ ≤ ENNReal.ofReal (C2 * K t / bracket v ^ 2) := hpot t ht2 ht1 x v
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hb1 : 1 ≤ bracket v ^ 2 := one_le_pow₀ (countTail_one_le_br v)
          calc C2 * K t / bracket v ^ 2 ≤ C2 * K t := div_le_self (by positivity) hb1
            _ ≤ C2 * KS := mul_le_mul_of_nonneg_left hKt hC2.le
  have hA1L : A1 ≤ (3 + ρ) ^ (19 / 6 : ℝ) * (ρ + 1) ^ (1 / 6 : ℝ) * L ^ (-(1 / 6 : ℝ)) := by
    rw [hA1_def]
    split_ifs with h
    · rw [mul_assoc]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by linarith) h (by norm_num)
    · positivity
  calc _ = ∫⁻ z, ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
          ∫⁻ y : (Submodule.span ℝ {z})ᗮ, carlemanCountF t x v L (v + z) (v + y) /
            ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) :=
        carleman v (carlemanCountF_measurable t x v L)
    _ ≤ ∫⁻ z, ENNReal.ofReal k * (ENNReal.ofReal A1 *
          ENNReal.ofReal (Wstar t x (v + z) / ‖z‖ ^ 2) + ENNReal.ofReal A2 * g2 (v + z)) :=
        lintegral_mono houter
    _ = ENNReal.ofReal k * (ENNReal.ofReal A1 *
          (∫⁻ z, ENNReal.ofReal (Wstar t x (v + z) / ‖z‖ ^ 2)) +
          ENNReal.ofReal A2 * ∫⁻ z, g2 (v + z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal k * (ENNReal.ofReal A1 * ENNReal.ofReal (C2 * KS) +
          ENNReal.ofReal A2 * ENNReal.ofReal (Cm * L ^ (-(1 / 6 : ℝ)))) := by
        refine mul_le_mul_right (add_le_add (mul_le_mul_right hpotS _)
          (mul_le_mul_right ?_ _)) _
        rw [lintegral_add_left_eq_self g2 v]
        exact hmom t ht x L hL
    _ = ENNReal.ofReal (k * (A1 * (C2 * KS) + A2 * (Cm * L ^ (-(1 / 6 : ℝ))))) := by
        rw [← ENNReal.ofReal_mul hA1, ← ENNReal.ofReal_mul hA2,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hk]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hLp : 0 ≤ L ^ (-(1 / 6 : ℝ)) := by positivity
        have h1 := mul_le_mul_of_nonneg_right hA1L (by positivity : (0 : ℝ) ≤ C2 * KS)
        have h2 : k * (A1 * (C2 * KS)) ≤
            k * ((3 + ρ) ^ (19 / 6 : ℝ) * (ρ + 1) ^ (1 / 6 : ℝ) * L ^ (-(1 / 6 : ℝ)) *
              (C2 * KS)) := mul_le_mul_of_nonneg_left h1 hk
        nlinarith

end BoltzmannBlowup.Torus
