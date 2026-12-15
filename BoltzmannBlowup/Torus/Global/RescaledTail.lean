module

public import BoltzmannBlowup.Torus.Global.LocalGain
public import BoltzmannBlowup.Torus.Conservation.VelocityTail

/-!
# Uniform velocity tails of the weight after time two

For the local extension of §5.1 (`sec:global`). For `t ≥ 2` the velocity
tails of the density of `W` and of the gain of `W` are small uniformly in time,
position and velocity (`localRescaled_density_tail`,
`localRescaled_gain_tail`). The proofs are those of `density_tail` and
`gain_tail` (`Conservation.VelocityTail`), with the plane estimate `eq:plane`
(2.4) after time two (`localSol_plane_late`) and the potential bound of
`Global.LocalGain` in place of their versions on the slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

private theorem localRescaled_one_le_br (u : Vel) : 1 ≤ bracket u :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖u‖])

private theorem localRescaled_one_le_log_br (u : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket u) := by
  have := localRescaled_one_le_br u
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

private theorem localRescaled_B_le_br (u : Vel) : B u ≤ 1 / bracket u ^ 3 := by
  have hb := localRescaled_one_le_br u
  have hdeg : degree κ = ((3 : ℕ) : ℝ) := by simp [degree, κ, Kernel.constant]
  unfold B profile
  rw [hdeg, Real.rpow_natCast]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (localRescaled_one_le_log_br u) (by norm_num))

private theorem localRescaled_inv_sq_measurable :
    Measurable fun z : Vel => ENNReal.ofReal (1 / ‖z‖ ^ 2) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

/-- Scaling of `∫_{|z|<r} |z|⁻² dz`. -/
private theorem localRescaled_lintegral_ball_inv_sq {r : ℝ} (hr : 0 < r) :
    ∫⁻ z : Vel, (Metric.ball (0 : Vel) r).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z =
      ENNReal.ofReal r *
        ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z := by
  set f : Vel → ℝ≥0∞ := (Metric.ball (0 : Vel) 1).indicator fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)
  have hf : Measurable f := localRescaled_inv_sq_measurable.indicator measurableSet_ball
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

private theorem localRescaled_lintegral_ball_one_inv_sq_lt_top :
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

private theorem localRescaled_bracket_add_ge {v z : Vel} (hz : ‖z‖ < bracket v / 2) :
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
private theorem localRescaled_W_near : ∃ C : ℝ, 0 < C ∧ ∀ t x (v z : Vel), ‖z‖ < bracket v / 2 →
    W t x (v + z) ≤ C / bracket v ^ 3 := by
  obtain ⟨CH, hCH, hH⟩ := H_le
  refine ⟨64 * (CH + 1), by positivity, fun t x v z hz => ?_⟩
  have hge := localRescaled_bracket_add_ge hz
  set b := bracket (v + z)
  have hb1 : 1 ≤ b := localRescaled_one_le_br _
  have hV : 0 < bracket v := lt_of_lt_of_le one_pos (localRescaled_one_le_br v)
  have hP : P (v + z) ≤ 1 / b ^ 3 := by
    unfold P
    calc bracket (v + z) ^ (-(3 + δ)) ≤ bracket (v + z) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num [δ])
      _ = 1 / b ^ 3 := by rw [Real.rpow_neg (by positivity), one_div]; norm_cast
  have hW : W t x (v + z) ≤ (CH + 1) / b ^ 3 := by
    have := hH t x (v + z)
    have hB := localRescaled_B_le_br (v + z)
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
private theorem localRescaled_potential_late : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ x v : Vel,
    ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (C * 1 / bracket v ^ 2) := by
  obtain ⟨Cd, hCd, hd⟩ := localSol_density_late
  obtain ⟨Cw, hCw, hw⟩ := localRescaled_W_near
  set I₁ := (∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator
    (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z).toReal
  have hI₁ : 0 ≤ I₁ := ENNReal.toReal_nonneg
  have hI₁' : ENNReal.ofReal I₁ = ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator
      (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z :=
    ENNReal.ofReal_toReal localRescaled_lintegral_ball_one_inv_sq_lt_top.ne
  refine ⟨4 * Cd + Cw * I₁ + 1, by positivity, ?_⟩
  intro t ht x v
  have hK1 : (1 : ℝ) ≤ 1 := le_rfl
  set V := bracket v
  have hV : 0 < V := lt_of_lt_of_le one_pos (localRescaled_one_le_br v)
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
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, localRescaled_lintegral_ball_inv_sq (by positivity), hI₁',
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
private theorem localRescaled_plane_fast_late : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ (x p : Vel) (r : ℝ), 0 < r →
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


/-- Orthogonal coordinates `x = t e + p` along the unit axis `e = y/|y|`. -/
private theorem localRescaled_frame_lintegral {y : Vel} (hy : y ≠ 0) {f : Vel → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Vel, f x) =
      ∫⁻ t : ℝ, ∫⁻ p : (Submodule.span ℝ {y})ᗮ, f (t • (‖y‖⁻¹ • y) + (p : Vel)) := by
  let K := Submodule.span ℝ {y}
  have ha : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have he : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne']
  have hK : (ℝ ∙ (‖y‖⁻¹ • y)) = K :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero ha.ne')) y
  let l : ℝ ≃ₗᵢ[ℝ] K :=
    (LinearIsometryEquiv.toSpanUnitSingleton _ he).trans (LinearIsometryEquiv.ofEq _ _ hK)
  let L : Vel ≃ᵐ K × Kᗮ := K.orthogonalDecomposition.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (K × Kᗮ)).symm
  have hL : MeasurePreserving L volume volume :=
    K.orthogonalDecomposition.measurePreserving.trans (WithLp.volume_preserving_ofLp K Kᗮ)
  have hLs (q : K × Kᗮ) : L.symm q = (q.1 : Vel) + q.2 := by
    simp [L]
  have hf' : Measurable (fun q : K × Kᗮ => f ((q.1 : Vel) + q.2)) :=
    hf.comp (show Measurable (fun q : K × Kᗮ => (q.1 : Vel) + q.2) by fun_prop)
  have h := hL.symm.lintegral_comp hf
  simp only [hLs] at h
  rw [← h, Measure.volume_eq_prod, lintegral_prod _ hf'.aemeasurable,
    ← l.measurePreserving.lintegral_comp (hf'.lintegral_prod_right' (ν := volume))]
  rfl

/-- The one-dimensional profile `max(1,|u|)^{-(1+δ)}`. -/
private def localRescaled_lineProfile (u : ℝ) : ℝ := max 1 |u| ^ (-(1 + δ))

private theorem localRescaled_lineProfile_integrable : Integrable localRescaled_lineProfile := by
  have hi : Integrable (fun u : ℝ => (1 + ‖u‖ ^ 2) ^ (-(1 + δ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [δ])
  refine (hi.const_mul (2 ^ ((1 + δ) / 2))).mono' ?_ (Eventually.of_forall fun u => ?_)
  · unfold localRescaled_lineProfile
    exact (by fun_prop : Continuous fun u : ℝ => max 1 |u|).measurable.pow_const _
      |>.aestronglyMeasurable
  · have hm : 0 < max 1 |u| := lt_of_lt_of_le one_pos (le_max_left _ _)
    unfold localRescaled_lineProfile
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + ‖u‖ ^ 2) / 2 ≤ max 1 |u| ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      have := le_max_left 1 |u|
      have := le_max_right 1 |u|
      nlinarith [sq_abs u, abs_nonneg u]
    have h2 : max 1 |u| ^ (-(1 + δ)) = (max 1 |u| ^ 2) ^ (-(1 + δ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; ring_nf
    rw [h2]
    calc (max 1 |u| ^ 2) ^ (-(1 + δ) / 2) ≤ ((1 + ‖u‖ ^ 2) / 2) ^ (-(1 + δ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num [δ])
      _ = 2 ^ ((1 + δ) / 2) * (1 + ‖u‖ ^ 2) ^ (-(1 + δ) / 2) := by
          rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, mul_comm,
            ← Real.rpow_neg (by norm_num)]
          ring_nf

/-- The integral of the one-dimensional profile. -/
private def localRescaled_lineMass : ℝ := ∫ u, localRescaled_lineProfile u

private theorem localRescaled_lintegral_lineProfile_scaled {r : ℝ} (hr : 0 < r) :
    ∫⁻ s : ℝ, ENNReal.ofReal (max r |s| ^ (-(1 + δ))) = ENNReal.ofReal (localRescaled_lineMass * r ^ (-δ)) := by
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (localRescaled_lineProfile u) := by
    unfold localRescaled_lineProfile
    exact ENNReal.measurable_ofReal.comp
      ((by fun_prop : Continuous fun u : ℝ => max 1 |u|).measurable.pow_const _)
  have hpt (s : ℝ) : ENNReal.ofReal (max r |s| ^ (-(1 + δ))) =
      ENNReal.ofReal (r ^ (-(1 + δ))) * ENNReal.ofReal (localRescaled_lineProfile (r⁻¹ * s)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold localRescaled_lineProfile
    have : max r |s| = r * max 1 |r⁻¹ * s| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr), mul_max_of_nonneg _ _ hr.le, mul_one,
        ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [this, Real.mul_rpow hr.le (by positivity)]
  have hmap := lintegral_map hm (measurable_const_mul r⁻¹) (μ := volume)
  rw [Real.map_volume_mul_left (inv_ne_zero hr.ne'), lintegral_smul_measure, inv_inv,
    abs_of_pos hr] at hmap
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hmap,
    ← ofReal_integral_eq_lintegral_ofReal localRescaled_lineProfile_integrable
      (Eventually.of_forall fun u => by unfold localRescaled_lineProfile; positivity),
    smul_eq_mul, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold localRescaled_lineMass
  rw [show -δ = 1 + -(1 + δ) by ring, Real.rpow_add hr, Real.rpow_one]
  ring

/-- Uniform density tail after time two: the mass of `W` above the bracket level `r`
is `O(r^{-δ})`. -/
theorem localRescaled_density_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t → ∀ (x : Vel) (r : ℝ),
    0 < r → ∫⁻ w, fastPart t x r w ≤ ENNReal.ofReal (C * r ^ (-δ)) := by
  obtain ⟨C, hC, hfast⟩ := localRescaled_plane_fast_late
  have hM : 0 ≤ localRescaled_lineMass := integral_nonneg fun u => by unfold localRescaled_lineProfile; positivity
  refine ⟨C * 1 * localRescaled_lineMass, by positivity, ?_⟩
  intro t ht x r hr
  have _ : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  set e : Vel := EuclideanSpace.single 0 1 with he
  have hne : ‖e‖ = 1 := by simp [he]
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at hne; exact zero_ne_one hne
  have hee : ‖e‖⁻¹ • e = e := by rw [hne, inv_one, one_smul]
  have hS : Module.finrank ℝ (Submodule.span ℝ {e})ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton he0
  have hmeas : Measurable (fastPart t x r) := by
    have hb : Continuous bracket := by unfold bracket; fun_prop
    exact (ENNReal.measurable_ofReal.comp (W_slice_measurable t x)).indicator
      (measurableSet_le measurable_const hb.measurable)
  rw [localRescaled_frame_lintegral he0 hmeas]
  simp_rw [hee]
  calc ∫⁻ s : ℝ, ∫⁻ p : (Submodule.span ℝ {e})ᗮ, fastPart t x r (s • e + (p : Vel))
      ≤ ∫⁻ s : ℝ, ENNReal.ofReal (C * 1) * ENNReal.ofReal (max r |s| ^ (-(1 + δ))) := by
        refine lintegral_mono fun s => ?_
        have hpos : 0 < max r |s| := lt_of_lt_of_le hr (le_max_left _ _)
        calc ∫⁻ p : (Submodule.span ℝ {e})ᗮ, fastPart t x r (s • e + (p : Vel))
            ≤ ∫⁻ p : (Submodule.span ℝ {e})ᗮ, fastPart t x (max r |s|) (s • e + (p : Vel)) := by
              refine lintegral_mono fun p => ?_
              have h12 : |s| ≤ bracket (s • e + (p : Vel)) := by
                have hin : ⟪s • e + (p : Vel), e⟫ = s := by
                  have hp : ⟪(p : Vel), e⟫ = 0 :=
                    Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.2
                  rw [inner_add_left, hp, inner_smul_left, real_inner_self_eq_norm_sq, hne]
                  simp
                have h1 : |s| ≤ ‖s • e + (p : Vel)‖ := by
                  have := abs_real_inner_le_norm (s • e + (p : Vel)) e
                  rwa [hin, hne, mul_one] at this
                exact h1.trans (Real.le_sqrt_of_sq_le (by linarith))
              unfold fastPart
              by_cases hw : max r |s| ≤ bracket (s • e + (p : Vel))
              · rw [indicator_of_mem (show s • e + (p : Vel) ∈ {u : Vel | max r |s| ≤ bracket u}
                  from hw), indicator_of_mem (show s • e + (p : Vel) ∈ {u : Vel | r ≤ bracket u}
                  from (le_max_left _ _).trans hw)]
              · have hr' : s • e + (p : Vel) ∉ {u : Vel | r ≤ bracket u} := fun h =>
                  hw (max_le h h12)
                rw [indicator_of_notMem hr']
                exact bot_le
          _ ≤ ENNReal.ofReal (C * 1 * max r |s| ^ (-(1 + δ))) :=
              hfast t ht x (s • e) _ hpos _ hS
          _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (C * 1) * ENNReal.ofReal (localRescaled_lineMass * r ^ (-δ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, localRescaled_lintegral_lineProfile_scaled hr]
    _ = ENNReal.ofReal (C * 1 * localRescaled_lineMass * r ^ (-δ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private theorem localRescaled_tailPair_measurable_comp {α : Type*} [MeasurableSpace α] (t : ℝ) (x : Vel)
    (r : ℝ) {f g : α → Vel} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => tailPair t x r (f p) (g p)) := by
  have hW := W_slice_measurable t x
  have hb : Continuous bracket := by unfold bracket; fun_prop
  unfold tailPair
  refine Measurable.ite ((measurableSet_le (hb.measurable.comp hf)
    (hb.measurable.comp hg)).inter (measurableSet_le measurable_const
      (hb.measurable.comp hg))) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (hW.comp hf)).mul
    (ENNReal.measurable_ofReal.comp (hW.comp hg))

private theorem localRescaled_tailProd_le (t : ℝ) (x : Vel) (r : ℝ) (a b : Vel) :
    tailProd t x r a b ≤ tailPair t x r a b + tailPair t x r b a := by
  unfold tailProd tailPair
  by_cases h : r ≤ max (bracket a) (bracket b)
  · rw [ite_eq_left h]
    rcases le_total (bracket a) (bracket b) with hab | hab
    · rw [ite_eq_left (show bracket a ≤ bracket b ∧ r ≤ bracket b from
        ⟨hab, by rwa [max_eq_right hab] at h⟩)]
      exact le_self_add
    · rw [ite_eq_left (show bracket b ≤ bracket a ∧ r ≤ bracket a from
        ⟨hab, by rwa [max_eq_left hab] at h⟩)]
      exact (le_of_eq (mul_comm _ _)).trans le_add_self
  · rw [ite_eq_right h]
    exact bot_le

private theorem localRescaled_div_sqrt_le {X : ℝ≥0∞} {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : z ≤ s) :
    X / ENNReal.ofReal s ≤ X * ENNReal.ofReal (1 / z) := by
  rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos hz]
  exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs)) X

/-- Uniform gain tail: the gain of `W` restricted to collisions whose faster outgoing
velocity has bracket at least `r` is `O(r^{-1-δ})`, uniformly after time two. -/
theorem localRescaled_gain_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t → ∀ (x v : Vel) (r : ℝ),
    0 < r → ∫⁻ p, tailProd t x r (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure ≤
      ENNReal.ofReal (C * 1 ^ 2 * r ^ (-(1 + δ))) := by
  obtain ⟨C1, hC1, hfast⟩ := localRescaled_plane_fast_late
  obtain ⟨C2, hC2, hpot⟩ := localRescaled_potential_late
  refine ⟨2 * (C1 / Real.pi * C2), by positivity, ?_⟩
  intro t ht x v r hr
  have : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  have hV1 : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hK : (0 : ℝ) ≤ 1 := zero_le_one
  set c := C1 * 1 * r ^ (-(1 + δ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hm : Measurable (Function.uncurry (tailPair t x r)) :=
    localRescaled_tailPair_measurable_comp t x r measurable_fst measurable_snd
  have hinner (z : Vel) (hz : z ≠ 0) :
      (∫⁻ y : (Submodule.span ℝ {z})ᗮ, tailPair t x r (v + z) (v + y) /
          ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
        ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal c := by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    calc _ ≤ ∫⁻ y : (Submodule.span ℝ {z})ᗮ, ENNReal.ofReal (W t x (v + z)) *
            ENNReal.ofReal (1 / ‖z‖) * fastPart t x r (v + y) := by
          refine lintegral_mono fun y => ?_
          have hsq : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
          refine (localRescaled_div_sqrt_le hz0 hsq).trans ?_
          unfold tailPair
          by_cases hle : bracket (v + z) ≤ bracket (v + (y : Vel)) ∧ r ≤ bracket (v + (y : Vel))
          · rw [ite_eq_left hle]
            unfold fastPart
            rw [indicator_of_mem (show v + (y : Vel) ∈ {u : Vel | r ≤ bracket u} from hle.2)]
            rw [mul_right_comm]
          · rw [ite_eq_right hle, zero_mul]
            exact bot_le
      _ = ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) *
            ∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPart t x r (v + y) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul_right (hfast t ht x v _ hr _
            (Submodule.finrank_orthogonal_span_singleton hz)) _
  have houter (z : Vel) :
      ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
        (∫⁻ y : (Submodule.span ℝ {z})ᗮ, tailPair t x r (v + z) (v + y) /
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
  have hV : Measurable (fun p : CollisionSpace => postV v p.1 p.2.val) := by
    unfold postV; fun_prop
  have hW' : Measurable (fun p : CollisionSpace => postW v p.1 p.2.val) := by
    unfold postW; fun_prop
  have hm2 : Measurable (fun p : CollisionSpace =>
      tailPair t x r (postV v p.1 p.2.val) (postW v p.1 p.2.val)) :=
    localRescaled_tailPair_measurable_comp t x r hV hW'
  calc _ ≤ ∫⁻ p, tailPair t x r (postV v p.1 p.2.val) (postW v p.1 p.2.val) +
          tailPair t x r (postW v p.1 p.2.val) (postV v p.1 p.2.val) ∂collisionMeasure :=
        lintegral_mono fun p => localRescaled_tailProd_le t x r _ _
    _ = 2 * ∫⁻ p, tailPair t x r (postV v p.1 p.2.val) (postW v p.1 p.2.val)
          ∂collisionMeasure := by
        have hs := lintegral_collision_swap v (fun a b => tailPair t x r b a)
        rw [lintegral_add_left hm2, ← hs, two_mul]
    _ = 2 * ∫⁻ z, ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
          ∫⁻ y : (Submodule.span ℝ {z})ᗮ, tailPair t x r (v + z) (v + y) /
            ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) := by
        rw [carleman v hm]
    _ ≤ 2 * ∫⁻ z, ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) :=
        mul_le_mul_right (lintegral_mono houter) 2
    _ = 2 * (ENNReal.ofReal (c / Real.pi) * ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 2 * (ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (C2 * 1 / bracket v ^ 2)) :=
        mul_le_mul_right (mul_le_mul_right (hpot t ht x v) _) 2
    _ ≤ 2 * (ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (C2 * 1)) := by
        gcongr
        exact div_le_self (by positivity) (one_le_pow₀ hV1)
    _ = ENNReal.ofReal (2 * (C1 / Real.pi * C2) * 1 ^ 2 * r ^ (-(1 + δ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [hc]
        ring
end BoltzmannBlowup.Torus
