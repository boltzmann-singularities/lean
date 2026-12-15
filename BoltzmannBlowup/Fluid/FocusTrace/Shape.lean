module

public import BoltzmannBlowup.Fluid.FocusTrace.Profile

/-!
# The trace determines the shape of the time singularity

The asymptotic loss profile in `sec:conclude` determines the exact
exponent of the time cusp at each fixed velocity. Cauchy's mean
value theorem gives a common normalization for the time increments
and identifies their weighted uniform limit as a multiple of the trace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace BoltzmannBlowup.Fluid.FocusTrace

open Mild

variable {ε T U B : ℝ} {F : Gas}

/-- At every velocity the leading order of the central time derivative
is the same as that of the density, with a negative sign. -/
theorem LossProfile.rate (h : LossProfile ε T F) (hε : 0 < ε) (hT : 0 < T)
    (hr : Observed T false F) {v : Vel} (hv : 0 < F T 0 v) :
    Law T (exponent false 0) (fun t => -deriv (fun s => F s 0 v) t) := by
  let C := F T 0 v / ε^2
  have hC : 0 < C := by unfold C; positivity
  have hw := speedWeight_pos v
  refine hr.density.transfer (a := C/2) (A := 2*C) (D := 0) (by positivity) (by positivity) ?_
  filter_upwards [(before_centre hT).eventually (h (speedWeight v * (C/2)) (by positivity)),
    hr.density.tendsto.eventually (eventually_gt_atTop 0)] with t ht hρ
  have hd : |-deriv (fun s => F s 0 v) t / rho F t 0 - C| ≤ C/2 :=
    le_of_mul_le_mul_left (ht v) hw
  have hh := abs_le.mp hd
  rw [sub_zero,add_zero]
  exact ⟨(le_div_iff₀ hρ).mp (by linarith only [hh.1]),(div_le_iff₀ hρ).mp
    (by linarith only [hh.2,hC])⟩

private theorem phase_continuity (hU : T ≤ U) (hf : Solution ε T U B F) (v : Vel) :
    ContinuousOn (fun t => F t 0 v) (Icc 0 T) :=
  hf.continuous.comp (f := fun t : ℝ => (t,0,v)) (by fun_prop)
    (fun _ ht => ⟨⟨ht.1,ht.2.trans hU⟩,trivial⟩)

/-- The two-sided increment law holds for every fixed velocity. -/
theorem LossProfile.cusp (h : LossProfile ε T F) (hε : 0 < ε) (hT : 0 < T)
    (hU : T ≤ U) (hf : Solution ε T U B F) (he : ClassicalSolution ε T F)
    (hr : Observed T false F) {v : Vel} (hv : 0 < F T 0 v) :
    Cusp T (1-exponent false 0) (fun t => F t 0 v) := by
  have hp : exponent false 0 < 1 := by
    norm_num [exponent,growth,Pulse.densityPower,Pulse.α,Pulse.κ,Pulse.β]
  exact (h.rate hε hT hr hv).increment hp (phase_continuity hU hf v)
    (fun _ ht => (time_differentiable he ht 0 v).differentiableWithinAt) hT

private theorem quotient_error {w a b u d C δ η : ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) (hd : 0 < d) (hδ : 0 < δ) (hη : 0 < η)
    (h₁ : δ ≤ d/2) (h₂ : δ ≤ η*d^2/(2*(C+d)))
    (hu : w * |u| ≤ C) (ha : w * |a-u| ≤ δ) (hb : |b-d| ≤ δ) :
    w * |a/b-u/d| ≤ η := by
  have hbd : d/2 ≤ b := by linarith only [(abs_le.mp hb).1,h₁]
  have hp := (half_pos hd).trans_le hbd
  rw [div_sub_div _ _ hp.ne' hd.ne',abs_div,abs_of_pos (mul_pos hp hd),
    ← mul_div_assoc,div_le_iff₀ (mul_pos hp hd)]
  have h₃ := (le_div_iff₀ (by positivity : 0 < 2*(C+d))).mp h₂
  rw [show a*d - b*u = (a-u)*d - (b-d)*u by ring]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hw.le).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hd]
  linarith only [mul_le_mul_of_nonneg_right ha hd.le,
    mul_le_mul_of_nonneg_left hb (mul_nonneg hw.le (abs_nonneg u)),
    mul_le_mul_of_nonneg_right hu hδ.le,h₃,mul_le_mul_of_nonneg_left hbd
    (mul_nonneg hη.le hd.le)]

/-- The entire singular time increment, normalized by its value at zero
velocity, converges to the normalized terminal profile. -/
def IncrementProfile (T : ℝ) (F : Gas) : Prop :=
  ∀ η > (0:ℝ), ∀ᶠ t in 𝓝[<] T, ∀ v, speedWeight v *
    |(F t 0 v - F T 0 v)/(F t 0 0 - F T 0 0) - F T 0 v/F T 0 0| ≤ η

private theorem ratio_derivative (h : LossProfile ε T F) (hε : 0 < ε) (hT : 0 < T)
    (hU : T ≤ U) (hB : 0 ≤ B) (hf : Solution ε T U B F)
    (hr : Observed T false F) (hp : 0 < F T 0 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[<] T, ∀ v, speedWeight v *
      |deriv (fun s => F s 0 v) t / deriv (fun s => F s 0 0) t - F T 0 v/F T 0 0| ≤ η := by
  let C := 2*B/ε^2
  let d := F T 0 0 / ε^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hd : 0 < d := by unfold d; positivity
  let δ := min (d/2) (η*d^2/(2*(C+d)))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [(before_centre hT).eventually (h δ hδ),
    hr.density.tendsto.eventually (eventually_gt_atTop 0)] with t ht hρ v
  have h₀ : |-deriv (fun s => F s 0 0) t / rho F t 0 - d| ≤ δ := by
    have hw : speedWeight 0 = 1 := by simp [speedWeight,bracket]
    simpa only [hw,one_mul,d] using ht 0
  have hv : speedWeight v * |F T 0 v / ε^2| ≤ C := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hε),← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    have hu := solution_tail hf hB ⟨hT.le,hU⟩ 0 v
    rw [abs_mul,abs_of_pos (speedWeight_pos v)] at hu
    exact hu.trans (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
      (Pulse.one_le_bracket _)))
  have hq := quotient_error (speedWeight_pos v) hC hd hδ hη (min_le_left _ _)
    (min_le_right _ _) hv (ht v) h₀
  unfold d at hq
  rw [div_div_div_cancel_right₀ hρ.ne',neg_div_neg_eq,
    div_div_div_cancel_right₀ (sq_pos_of_pos hε).ne'] at hq
  exact hq

/-- Cauchy's mean value theorem transfers the uniform profile of the
derivative to the time increment, without using a limit for the scaled
density itself. -/
theorem LossProfile.increment (h : LossProfile ε T F) (hε : 0 < ε) (hT : 0 < T)
    (hU : T ≤ U) (hB : 0 ≤ B) (hf : Solution ε T U B F) (he : ClassicalSolution ε T F)
    (hr : Observed T false F) (hp : 0 < F T 0 0) : IncrementProfile T F := by
  intro η hη
  have hd := (h.rate hε hT hr hp).tendsto.eventually (eventually_gt_atTop 0)
  obtain ⟨a,ha,hb⟩ := (nhdsLT_basis T).eventually_iff.mp
    ((ratio_derivative h hε hT hU hB hf hr hp hη).and hd)
  obtain ⟨_,_,c,hc,_,_,hl⟩ := h.cusp hε hT hU hf he hr hp
  filter_upwards [eventually_before hT,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha),hl]
    with t ht hat ht' v
  have hs := Icc_subset_Icc_left (b := T) ht.1
  let f (w : Vel) (s : ℝ) := F s 0 w
  have hc' (w) : ContinuousOn (f w) (Icc t T) := (phase_continuity hU hf w).mono hs
  have hd' (w) (s) (hx : s ∈ Ioo t T) : HasDerivAt (f w) (deriv (f w) s) s :=
    (time_differentiable he ⟨ht.1.trans_lt hx.1,hx.2⟩ 0 w).hasDerivAt
  obtain ⟨s,hx,hs⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (f v) (deriv (f v)) ht.2
    (hc' _) (hd' _) (f 0) (deriv (f 0)) (hc' _) (hd' _)
  obtain ⟨hratio,hn⟩ := hb (show s ∈ Ioo a T from ⟨lt_trans hat hx.1,hx.2⟩)
  have h₁ : 0 < f 0 t - f 0 T := (mul_pos hc
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)).trans_le ht'.1
  have h₂ : deriv (f 0) s ≠ 0 := (neg_pos.mp hn).ne
  have heq : (f v t - f v T)/(f 0 t - f 0 T) = deriv (f v) s / deriv (f 0) s := by
    rw [div_eq_div_iff h₁.ne' h₂]
    linarith only [hs]
  change speedWeight v * |(f v t - f v T)/(f 0 t - f 0 T) - F T 0 v/F T 0 0| ≤ η
  rw [heq]
  exact hratio v

end BoltzmannBlowup.Fluid.FocusTrace
