module

public import BoltzmannBlowup.Torus.Construction.GainBound
public import BoltzmannBlowup.Torus.Global.LocalWeight
public import BoltzmannBlowup.Torus.Global.LocalPlane

/-!
# The gain of the weight after time two

For the local extension of §5.1 (`sec:global`). For `t ≥ 2` the plane estimate
`eq:plane` (2.4) holds with `K = 1` (`localSol_plane_late`). Together with the
density estimate `localSol_density_late`, the proofs of `potential_estimate`
and `gain_estimate` give the potential bound and `eq:gain` (2.6) with `K = 1`,
uniformly in `t ≥ 2` (`localSol_potential_late`, `localSol_gain_late`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- (§5.1) The plane estimate (2.4) with `K = 1` after time two: for `|τ| ≥ 1` only lattice
points within distance `O(1)` of the image plane `x + τ(p + S)` contribute, and they are
counted with an anisotropic Gaussian (`localPlane_plane_late`), giving `R^{-7/3} ≤ R^{-1-δ}` for the
lattice part. -/
theorem localSol_plane_late : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ (x p : Vel) (R : ℝ), 1 ≤ R →
    ∀ S : Submodule ℝ Vel, Module.finrank ℝ S = 2 →
      ∫⁻ y : S, (shell R).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) ≤
        ENNReal.ofReal (C * R ^ (-(1 + δ))) :=
  localPlane_plane_late

private theorem one_le_br (u : Vel) : 1 ≤ bracket u :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖u‖])

private theorem one_le_log_br (u : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket u) := by
  have := one_le_br u
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

private theorem B_le_br (u : Vel) : B u ≤ 1 / bracket u ^ 3 := by
  have hb := one_le_br u
  have hdeg : degree κ = ((3 : ℕ) : ℝ) := by simp [degree, κ, Kernel.constant]
  unfold B profile
  rw [hdeg, Real.rpow_natCast]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (one_le_log_br u) (by norm_num))

private theorem inv_sq_measurable' :
    Measurable fun z : Vel => ENNReal.ofReal (1 / ‖z‖ ^ 2) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

/-- Scaling of `∫_{|z|<r} |z|⁻² dz`. -/
private theorem lintegral_ball_inv_sq' {r : ℝ} (hr : 0 < r) :
    ∫⁻ z : Vel, (Metric.ball (0 : Vel) r).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z =
      ENNReal.ofReal r *
        ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z := by
  set f : Vel → ℝ≥0∞ := (Metric.ball (0 : Vel) 1).indicator fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)
  have hf : Measurable f := inv_sq_measurable'.indicator measurableSet_ball
  have hpt : ∀ z : Vel, (Metric.ball (0 : Vel) r).indicator
      (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z = ENNReal.ofReal (r⁻¹ ^ 2) * f (r⁻¹ • z) := by
    intro z
    have hn : ‖r⁻¹ • z‖ = r⁻¹ * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hiff : z ∈ Metric.ball (0 : Vel) r ↔ r⁻¹ • z ∈ Metric.ball (0 : Vel) 1 := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, hn, inv_mul_lt_one₀ hr]
    by_cases hz : z ∈ Metric.ball (0 : Vel) r
    · simp only [f]
      rw [indicator_of_mem hz, indicator_of_mem (hiff.mp hz), ← ENNReal.ofReal_mul (by positivity),
        hn]
      congr 1
      rw [mul_pow, one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    · simp only [f]
      rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hiff.mpr h)), mul_zero]
  have hmap := Measure.map_addHaar_smul (volume : Measure Vel) (inv_ne_zero hr.ne')
  have hscale : ∫⁻ z : Vel, f (r⁻¹ • z) = ENNReal.ofReal |((r⁻¹) ^ 3)⁻¹| * ∫⁻ z, f z := by
    rw [← lintegral_map hf (measurable_const_smul _), hmap, lintegral_smul_measure,
      finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [inv_pow, inv_inv]
  rw [abs_of_pos (by positivity)]
  field_simp

private theorem lintegral_ball_one_inv_sq_lt_top' :
    ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z
      < ∞ := by
  have hint : IntegrableOn (fun z : Vel => 1 / ‖z‖ ^ 2) (Metric.ball (0 : Vel) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
      (ae_of_all _ fun z => le_of_eq ?_)
      (by fun_prop : Measurable fun z : Vel => 1 / ‖z‖ ^ 2).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _),
      one_div]
    norm_cast
  rw [lintegral_indicator measurableSet_ball]
  exact hint.lintegral_lt_top

private theorem bracket_add_ge' {v z : Vel} (hz : ‖z‖ < bracket v / 2) :
    bracket v / 4 ≤ bracket (v + z) := by
  have hb := bracket_sq v
  have hb' := bracket_sq (v + z)
  have hpos : 0 ≤ bracket (v + z) := Real.sqrt_nonneg _
  have hv0 : 0 ≤ bracket v := Real.sqrt_nonneg _
  have hle : bracket v ≤ 1 + ‖v‖ := by
    have : bracket v ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
    nlinarith [norm_nonneg v]
  have htri : ‖v‖ - ‖z‖ ≤ ‖v + z‖ := by
    have := norm_sub_le (v + z) z
    simp only [add_sub_cancel_right] at this
    linarith
  apply le_of_pow_le_pow_left₀ two_ne_zero hpos
  rw [hb']
  rcases le_or_gt ‖v‖ 3 with hv | hv
  · nlinarith [norm_nonneg v, sq_nonneg ‖v + z‖]
  · have h1 : ‖v‖ / 3 ≤ ‖v + z‖ := by nlinarith
    have h2 : (‖v‖ / 3) ^ 2 ≤ ‖v + z‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [norm_nonneg v]

/-- Near bound: `W(v+z) ≲ V⁻³` on `|z| < V/2`. -/
private theorem W_near' : ∃ C : ℝ, 0 < C ∧ ∀ t x (v z : Vel), ‖z‖ < bracket v / 2 →
    W t x (v + z) ≤ C / bracket v ^ 3 := by
  obtain ⟨CH, hCH, hH⟩ := H_le
  refine ⟨64 * (CH + 1), by positivity, fun t x v z hz => ?_⟩
  have hge := bracket_add_ge' hz
  set b := bracket (v + z)
  have hb1 : 1 ≤ b := one_le_br _
  have hV : 0 < bracket v := lt_of_lt_of_le one_pos (one_le_br v)
  have hP : P (v + z) ≤ 1 / b ^ 3 := by
    unfold P
    calc bracket (v + z) ^ (-(3 + δ)) ≤ bracket (v + z) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num [δ])
      _ = 1 / b ^ 3 := by rw [Real.rpow_neg (by positivity), one_div]; norm_cast
  have hW : W t x (v + z) ≤ (CH + 1) / b ^ 3 := by
    have := hH t x (v + z)
    have hB := B_le_br (v + z)
    unfold W
    calc H t x (v + z) + P (v + z) ≤ CH * (1 / b ^ 3) + 1 / b ^ 3 := by
          gcongr; exact this.trans (mul_le_mul_of_nonneg_left hB hCH.le)
      _ = _ := by ring
  refine hW.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : bracket v ^ 3 ≤ 64 * b ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hge 3
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ CH + 1)]

/- The potential bound `∫ W(v+z)|z|⁻² dz ≲ V⁻²` uniformly in `t ≥ 2`. -/
private theorem localSol_potential_late : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ x v : Vel,
    ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (C * 1 / bracket v ^ 2) := by
  obtain ⟨Cd, hCd, hd⟩ := localSol_density_late
  obtain ⟨Cw, hCw, hw⟩ := W_near'
  set I₁ := (∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator
    (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z).toReal
  have hI₁ : 0 ≤ I₁ := ENNReal.toReal_nonneg
  have hI₁' : ENNReal.ofReal I₁ = ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator
      (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z :=
    ENNReal.ofReal_toReal lintegral_ball_one_inv_sq_lt_top'.ne
  refine ⟨4 * Cd + Cw * I₁ + 1, by positivity, ?_⟩
  intro t ht x v
  have hK1 : (1 : ℝ) ≤ 1 := le_rfl
  set V := bracket v
  have hV : 0 < V := lt_of_lt_of_le one_pos (one_le_br v)
  set bl := Metric.ball (0 : Vel) (V / 2)
  have hWc : Continuous fun z : Vel => W t x (v + z) :=
    W_continuous.comp (f := fun z : Vel => (t, x, v + z)) (by fun_prop)
  have hpt : ∀ z : Vel, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (W t x (v + z)) +
        ENNReal.ofReal (Cw / V ^ 3) * bl.indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z := by
    intro z
    have hW0 : 0 ≤ W t x (v + z) := (W_pos t x (v + z)).le
    by_cases hz : z ∈ bl
    · rw [indicator_of_mem hz]
      refine le_add_left ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ball_zero_iff] at hz
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hw t x v z hz) (by positivity)
    · rw [indicator_of_notMem hz, mul_zero, add_zero, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ball_zero_iff, not_lt] at hz
      have hz2 : V ^ 2 / 4 ≤ ‖z‖ ^ 2 := by nlinarith
      have hz0 : 0 < ‖z‖ ^ 2 := by nlinarith
      rw [div_mul_eq_mul_div, mul_comm, div_le_div_iff₀ hz0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hz2 hW0]
  calc ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2)
      ≤ ∫⁻ z, (ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (W t x (v + z)) +
        ENNReal.ofReal (Cw / V ^ 3) * bl.indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (4 / V ^ 2) * (∫⁻ w, ENNReal.ofReal (W t x w)) +
        ENNReal.ofReal (Cw / V ^ 3) * (ENNReal.ofReal (V / 2) * ENNReal.ofReal I₁) := by
        have hm : Measurable fun z : Vel =>
            ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (W t x (v + z)) :=
          measurable_const.mul (ENNReal.measurable_ofReal.comp hWc.measurable)
        rw [lintegral_add_left hm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ball_inv_sq' (by positivity), hI₁',
          lintegral_add_left_eq_self (fun w => ENNReal.ofReal (W t x w)) v]
    _ ≤ ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (Cd * 1) +
        ENNReal.ofReal (Cw / V ^ 3) * (ENNReal.ofReal (V / 2) * ENNReal.ofReal I₁) := by
        gcongr; rw [mul_one]; exact hd t ht x
    _ = ENNReal.ofReal (4 * Cd * 1 / V ^ 2 + Cw * I₁ / 2 / V ^ 2) := by
        have hK0 : (0 : ℝ) ≤ 1 := zero_le_one
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1; field_simp
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hK0 : (0 : ℝ) ≤ 1 := zero_le_one
        rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ Cw * I₁ + 1),
          mul_nonneg hCw.le hI₁]

/- Summing (2.4) over dyadic shells above `max 1 r`, after time two. -/
private theorem localSol_plane_fast_late : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ (x p : Vel) (r : ℝ), 0 < r →
    ∀ S : Submodule ℝ Vel, Module.finrank ℝ S = 2 →
      ∫⁻ y : S, fastPart t x r (p + y) ≤ ENNReal.ofReal (C * 1 * r ^ (-(1 + δ))) := by
  obtain ⟨C, hC, hplane'⟩ := localSol_plane_late
  have hplane : ∀ t : ℝ, 2 ≤ t → ∀ (x p : Vel) (R : ℝ), 1 ≤ R →
      ∀ S : Submodule ℝ Vel, Module.finrank ℝ S = 2 →
        ∫⁻ y : S, (shell R).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) ≤
          ENNReal.ofReal (C * 1 * R ^ (-(1 + δ))) := fun t ht x p R hR S hS => by
    rw [mul_one]; exact hplane' t ht x p R hR S hS
  have ha : 0 < 1 + δ := by unfold δ; norm_num
  have hq : 0 < 1 - (2 : ℝ) ^ (-(1 + δ)) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨C / (1 - (2 : ℝ) ^ (-(1 + δ))), div_pos hC hq, ?_⟩
  intro t ht x p r hr S hS
  set R₀ := max 1 r with hR₀
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀1
  have hK : (0 : ℝ) ≤ 1 := zero_le_one
  have hpt (u : Vel) : fastPart t x r u ≤
      ∑' n : ℕ, (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (W t x u)) u := by
    unfold fastPart
    by_cases hu : r ≤ bracket u
    · have hb1 : 1 ≤ bracket u := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
      have hx : 1 ≤ bracket u / R₀ := by
        rw [one_le_div hR₀pos]; exact max_le hb1 hu
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
      have hmem : u ∈ shell ((2 : ℝ) ^ n * R₀) := by
        constructor
        · rwa [le_div_iff₀ hR₀pos] at hn1
        · rw [div_lt_iff₀ hR₀pos, pow_succ] at hn2
          linarith
      rw [indicator_of_mem (show u ∈ {u : Vel | r ≤ bracket u} from hu)]
      refine le_trans (le_of_eq ?_) (le_tsum _ n)
      rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem (show u ∉ {u : Vel | r ≤ bracket u} from hu)]
      exact bot_le
  have hmeas (n : ℕ) : AEMeasurable (fun y : S =>
      (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y)) := by
    have hb : Continuous bracket := by unfold bracket; fun_prop
    have hs : MeasurableSet (shell ((2 : ℝ) ^ n * R₀)) :=
      (measurableSet_le measurable_const hb.measurable).inter
        (measurableSet_lt hb.measurable measurable_const)
    exact (((ENNReal.measurable_ofReal.comp (W_slice_measurable t x)).indicator hs).comp
      (measurable_const.add measurable_subtype_coe)).aemeasurable
  have hsum := dyadic_tail ha hR₀pos
  have hterm (n : ℕ) : 0 ≤ C * 1 * ((2 : ℝ) ^ n * R₀) ^ (-(1 + δ)) := by positivity
  calc ∫⁻ y : S, fastPart t x r (p + y)
      ≤ ∫⁻ y : S, ∑' n : ℕ,
          (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) :=
        lintegral_mono fun y => hpt _
    _ = ∑' n : ℕ, ∫⁻ y : S,
          (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) :=
        lintegral_tsum hmeas
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * 1 * ((2 : ℝ) ^ n * R₀) ^ (-(1 + δ))) :=
        CompleteLattice.summable.tsum_le_tsum (fun n => hplane t ht x p _
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR₀1) S hS) CompleteLattice.summable
    _ = ENNReal.ofReal (C * 1 * (R₀ ^ (-(1 + δ)) / (1 - (2 : ℝ) ^ (-(1 + δ))))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hterm ((hsum.mul_left (C * 1)).summable),
          (hsum.mul_left (C * 1)).tsum_eq]
    _ ≤ ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-(1 + δ))) * 1 * r ^ (-(1 + δ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : R₀ ^ (-(1 + δ)) ≤ r ^ (-(1 + δ)) :=
          Real.rpow_le_rpow_of_nonpos hr (le_max_right _ _) (by linarith)
        rw [show C / (1 - (2 : ℝ) ^ (-(1 + δ))) * 1 * r ^ (-(1 + δ)) =
          C * 1 * (r ^ (-(1 + δ)) / (1 - (2 : ℝ) ^ (-(1 + δ)))) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hq.le) (by positivity)

private theorem gain_arith' {V : ℝ} (hV : 0 < V) :
    (V / Real.sqrt 2) ^ (-(1 + δ)) / V ^ 2 = Real.sqrt 2 ^ (1 + δ) * V ^ (-(3 + δ)) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [show -(3 + δ) = -(1 + δ) - 2 by ring, Real.rpow_sub hV, Real.rpow_two,
    Real.div_rpow hV.le hs.le, Real.rpow_neg hs.le]
  have h1 : 0 < Real.sqrt 2 ^ (1 + δ) := by positivity
  field_simp

private theorem div_sqrt_le' {X : ℝ≥0∞} {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : z ≤ s) :
    X / ENNReal.ofReal s ≤ X * ENNReal.ofReal (1 / z) := by
  rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos hz]
  exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs)) X

/- (2.6) with `K = 1` after time two. -/
private theorem localSol_gain_late_aux : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ x v : Vel,
    ∫⁻ p, ENNReal.ofReal (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (C * 1 * P v) := by
  obtain ⟨C1, hC1, hfast⟩ := localSol_plane_fast_late
  obtain ⟨C2, hC2, hpot⟩ := localSol_potential_late
  have hs2 : 0 < Real.sqrt 2 := by positivity
  refine ⟨2 * (C1 * Real.sqrt 2 ^ (1 + δ) / Real.pi * C2), by positivity, ?_⟩
  intro t ht x v
  have : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  set V := bracket v with hVdef
  have hV : 0 < V := by rw [hVdef]; unfold bracket; positivity
  have hK : (0 : ℝ) ≤ 1 := zero_le_one
  set c := C1 * 1 * (V / Real.sqrt 2) ^ (-(1 + δ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hinner (z : Vel) (hz : z ≠ 0) :
      (∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPair t x (v + z) (v + y) /
          ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
        ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal c := by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    calc _ ≤ ∫⁻ y : (Submodule.span ℝ {z})ᗮ, ENNReal.ofReal (W t x (v + z)) *
            ENNReal.ofReal (1 / ‖z‖) * fastPart t x (V / Real.sqrt 2) (v + y) := by
          refine lintegral_mono fun y => ?_
          have hy : ⟪z, (y : Vel)⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
          have hsq : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
          refine (div_sqrt_le' hz0 hsq).trans ?_
          unfold fastPair
          by_cases hle : bracket (v + z) ≤ bracket (v + (y : Vel))
          · rw [ite_eq_left hle]
            have hf : V / Real.sqrt 2 ≤ bracket (v + (y : Vel)) := bracket_fast v z y hy hle
            unfold fastPart
            rw [indicator_of_mem (show v + (y : Vel) ∈ {u : Vel | V / Real.sqrt 2 ≤ bracket u} from hf)]
            rw [mul_right_comm]
          · rw [ite_eq_right hle, zero_mul]
            exact bot_le
      _ = ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) *
            ∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPart t x (V / Real.sqrt 2) (v + y) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul_right (hfast t ht x v _ (div_pos hV hs2) _
            (Submodule.finrank_orthogonal_span_singleton hz)) _
  have houter (z : Vel) :
      ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
        (∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPair t x (v + z) (v + y) /
          ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
        ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) := by
    by_cases hz : z = 0
    · simp [hz]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hW := (W_pos t x (v + z)).le
    refine (mul_le_mul_right (hinner z hz) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  calc _ ≤ 2 * ∫⁻ p, fastPair t x (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure :=
        gain_le_two_fast t x v
    _ = 2 * ∫⁻ z, ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
          ∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPair t x (v + z) (v + y) /
            ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) := by
        rw [carleman v (fastPair_measurable t x)]
    _ ≤ 2 * ∫⁻ z, ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) :=
        mul_le_mul_right (lintegral_mono houter) 2
    _ = 2 * (ENNReal.ofReal (c / Real.pi) * ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 2 * (ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (C2 * 1 / V ^ 2)) :=
        mul_le_mul_right (mul_le_mul_right (hpot t ht x v) _) 2
    _ = ENNReal.ofReal (2 * (C1 * Real.sqrt 2 ^ (1 + δ) / Real.pi * C2) * 1 * P v) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        have h := gain_arith' hV
        have h1 : 0 < Real.sqrt 2 ^ (1 + δ) := by positivity
        have h' : V ^ (-(3 + δ)) = (V / Real.sqrt 2) ^ (-(1 + δ)) / V ^ 2 / Real.sqrt 2 ^ (1 + δ) := by
          rw [h]; field_simp
        unfold P
        rw [← hVdef, h', hc]
        field_simp

/-- (2.6) with `K = 1` after time two: the gain of the weight is bounded by `C P`. -/
theorem localSol_gain_late : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ x v : Vel,
    ∫⁻ p, ENNReal.ofReal (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val))
      ∂collisionMeasure ≤ ENNReal.ofReal (C * P v) := by
  obtain ⟨C, hC, h⟩ := localSol_gain_late_aux
  exact ⟨C, hC, fun t ht x v => by simpa using h t ht x v⟩

end BoltzmannBlowup.Torus
