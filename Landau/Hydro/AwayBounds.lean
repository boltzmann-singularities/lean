module

public import Landau.Hydro.Slab
public import Landau.Data.Statements

/-!
# Control of the moments outside the focal region

Section 4.2, after (1.4) (`eq:hydro`). We take the spatial distance
to be at least 2d and split according to whether the free coordinate
has norm at least d. One part has a time-independent integrable bound.
The translated contribution in `tailBound` has integral tending to zero,
uniformly in position. The time-one trace inherits the first bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Landau

/-- The zeroth component of the trace convergence controls the entire
phase space uniformly. -/
theorem Trace.tendsto_uniformly {f : Gas} {F : Phase → ℝ} (hF : Trace f F) :
    TendstoUniformly (fun t (z : Phase) => f t z.1 z.2) F (𝓝[<] 1) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have h := Metric.tendstoUniformly_iff.mp (hF.2.1 0 (by decide)).2 δ hδ
  simpa only [dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    ← map_sub, LinearIsometryEquiv.norm_map] using h

namespace Hydro

/-- Envelope for the weighted profile away from the compressed free coordinate. -/
def farBound (ε C d : ℝ) (v : Vel) : ℝ := amplitude ε C / d ^ 10 * Phi v

/-- Envelope for the translated part in the small free-coordinate region. -/
def tailBound (ε C d s : ℝ) (x v : Vel) : ℝ :=
  amplitude ε C / L (d / s) ^ (3 / 4 : ℝ) *
    Phi (D (d / s) • x + (D (d / s) * s) • v)

/-- An explicit upper bound for the total translated contribution. -/
def tailMass (ε C d s : ℝ) : ℝ :=
  amplitude ε C / L (d / s) ^ (3 / 4 : ℝ) * (d ^ 3)⁻¹ * ∫ y, Phi y

/-- The far envelope is integrable for every positive distance. -/
theorem integrable_farBound (ε C d : ℝ) : Integrable (farBound ε C d) :=
  integrable_Phi.const_mul _

/-- Nonnegativity of the time-independent envelope. -/
theorem farBound_nonneg {ε : ℝ} (hε : 0 < ε) (C d : ℝ) (v : Vel) :
    0 ≤ farBound ε C d v :=
  mul_nonneg (div_nonneg (amplitude_pos hε C).le (by positivity)) (Phi_pos _).le

/-- Integrability of the translated envelope for positive distances and times. -/
theorem integrable_tailBound (ε C : ℝ) {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (x : Vel) :
    Integrable (tailBound ε C d s x) :=
  (integrable_translated_Phi (mul_pos (D_pos (div_pos hd hs)) hs) _).const_mul _

/-- The Jacobian is at most d⁻³, leaving logarithmic decay. -/
theorem integral_tailBound_le {ε : ℝ} (hε : 0 < ε) (C : ℝ)
    {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (x : Vel) :
    (∫ v, tailBound ε C d s x v) ≤ tailMass ε C d s := by
  have hr := div_pos hd hs
  have hD := D_pos hr
  have hL := L_pos hr.le
  have hA := amplitude_pos hε C
  have he : d ≤ D (d / s) * s := (div_le_iff₀ hs).mp (le_D hr.le)
  rw [tailMass]
  unfold tailBound
  rw [integral_const_mul, integral_translated_Phi (mul_pos hD hs), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos hd _) (pow_le_pow_left₀ hd.le he _)) (by positivity))
    (integral_nonneg fun _ => (Phi_pos _).le)

/-- Vanishing mass of the translated envelope, uniformly in x. -/
theorem tendsto_tailMass (ε C : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t => tailMass ε C d (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => d / (1 - t)) (𝓝[<] 1) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      (tendsto_inv_nhdsGT_zero.comp tendsto_remaining_time).const_mul_atTop hd
  have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp (tendsto_L.comp hr)
  simpa only [zero_mul, Function.comp_apply, tailMass] using ((hL.const_div_atTop (amplitude ε C)).mul_const
    ((d ^ 3)⁻¹)).mul_const (∫ y, Phi y)

/-- Algebraic localisation away from y = 0 gives ten powers of velocity. -/
theorem Phi_scaled_le {d : ℝ} (hd : 0 < d) {y : Vel} (hy : d ≤ ‖y‖) (v : Vel) :
    Phi (D (bracket v) • y) ≤ 1 / d ^ 10 * Phi v := by
  have hb := bracket_pos v
  have h : bracket v * d ≤ ‖D (bracket v) • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (D_pos hb).le]
    exact mul_le_mul (le_D hb.le) hy hd.le (D_pos hb).le
  unfold Phi
  rw [← mul_div_mul_comm, one_mul, mul_comm (d ^ 10), ← bracket_sq v,
    show d ^ 10 = (d ^ 2) ^ 5 by ring, ← mul_pow, ← mul_pow]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (mul_pos hb hd).le h 2).trans
    (le_add_of_nonneg_left zero_le_one)) 5

/-- Control at velocities whose free coordinate is separated from zero. -/
theorem weighted_le_farBound {ε C d : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    (hd : 0 < d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {x v : Vel}
    (hy : d ≤ ‖x + (1 - t) • v‖) :
    (1 + ‖v‖ ^ 2) * |f t x v| ≤ farBound ε C d v := by
  have hA := amplitude_pos hε C
  have h := Real.one_le_rpow (one_le_L (bracket_pos v).le) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  refine (weighted_le_sharp hε hf ht x v).trans ?_
  exact (mul_le_mul (div_le_self hA.le h) (Phi_scaled_le hd hy v) (Phi_pos _).le hA.le).trans_eq
    (by unfold farBound; ring)

/-- Control at large velocities using monotonicity at the radius d/s. -/
theorem weighted_le_tailBound {ε C d : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    (hd : 0 < d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : Vel) {v : Vel}
    (hv : d / (1 - t) ≤ bracket v) :
    (1 + ‖v‖ ^ 2) * |f t x v| ≤ tailBound ε C d (1 - t) x v := by
  have hr := div_pos hd (sub_pos.mpr ht.2)
  have hb := bracket_pos v
  have hA := amplitude_pos hε C
  have hl := L_pos hr.le
  have hL := L_strictMonoOn.monotoneOn hr.le hb.le hv
  have hD := D_strictMonoOn.monotoneOn hr.le hb.le hv
  refine (weighted_le_sharp hε hf ht x v).trans ?_
  rw [tailBound, mul_smul, ← smul_add]
  refine mul_le_mul (div_le_div_of_nonneg_left hA.le (by positivity)
    (Real.rpow_le_rpow hl.le hL (by norm_num))) (Phi_le_of_norm_le ?_) (Phi_pos _).le
    (by positivity)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (D_pos hr).le, Real.norm_of_nonneg (D_pos hb).le]
  exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)

/-- The two envelopes cover all velocities, uniformly for positions of norm at least 2d. -/
theorem weighted_away {ε C d : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    (hd : 0 < d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {x : Vel} (hx : 2 * d ≤ ‖x‖) (v : Vel) :
    (1 + ‖v‖ ^ 2) * |f t x v| ≤ farBound ε C d v + tailBound ε C d (1 - t) x v := by
  have hs := sub_pos.mpr ht.2
  by_cases hy : d ≤ ‖x + (1 - t) • v‖
  · have ha := amplitude_pos hε C
    have hl := L_pos (div_pos hd hs).le
    exact (weighted_le_farBound hε hf hd ht hy).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (Phi_pos _).le))
  have h := norm_sub_le (x + (1 - t) • v) ((1 - t) • v)
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs.le] at h
  have hv : d / (1 - t) ≤ ‖v‖ := by rw [div_le_iff₀ hs, mul_comm]; linarith
  exact (weighted_le_tailBound hε hf hd ht x (hv.trans (norm_le_bracket _))).trans
    (le_add_of_nonneg_left (farBound_nonneg hε C d v))

/-- The trace at positive distance inherits the time-independent envelope. -/
theorem trace_weighted_away {ε C d : ℝ} {f : Gas} {F : Phase → ℝ}
    (hε : 0 < ε) (hf : ProfileBound ε C f) (hF : Trace f F)
    (hd : 0 < d) {x : Vel} (hx : 2 * d ≤ ‖x‖) (v : Vel) :
    (1 + ‖v‖ ^ 2) * |F (x, v)| ≤ farBound ε C d v := by
  have h := hF.tendsto_uniformly.tendsto_at (x, v)
  have hlim : Tendsto (fun t : ℝ => ‖x + (1 - t) • v‖) (𝓝[<] 1) (𝓝 ‖x‖) := by
    simpa only [zero_smul, add_zero] using
      ((tendsto_remaining_time.mono_right nhdsWithin_le_nhds).smul
        (tendsto_const_nhds (x := v))).const_add x |>.norm
  refine le_of_tendsto (h.abs.const_mul (1 + ‖v‖ ^ 2)) ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one,
    hlim.eventually_const_lt (by linarith : d < ‖x‖)] with t ht hy
  exact weighted_le_farBound hε hf hd ht hy.le

end Hydro
end Landau
