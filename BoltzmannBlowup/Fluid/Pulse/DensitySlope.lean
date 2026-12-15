module

public import BoltzmannBlowup.Fluid.Pulse.CurrentRate
public import BoltzmannBlowup.Fluid.Pulse.MomentSums

/-!
# Rescaled spatial gradient of a single density

In the bounded case of `sec:conclude`, the average of the full
derivative has two powers of angular decay. The derivative of the
spatial dilation contributes a linear factor that cancels in L³.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {S : Packets} {n : ℕ} {ε T t d : ℝ}

private theorem combined_slope : ∃ C : ℝ, 0 < C ∧ ∀ {S : Packets} {n}, Ready S n →
    ∀ d, d ≤ 1/128 → ∀ L y w, ‖dy (combined S d n L) y w‖ ≤ C * sc n (-d) := by
  obtain ⟨C,hC,h⟩ := mask_slope
  refine ⟨1+2*C,by positivity,fun {S n} hn d hd L y w => ?_⟩
  have hm := ((mask_sample n L).slice w).differentiable (by simp) y
  let f := fun x => raw S n L x w
  have hf : DifferentiableAt ℝ f y := ((hn.raw_sample L).slice w).differentiable (by simp) y
  have hr := (hn.raw_slope L y w).trans
    (mul_le_of_le_one_right (sc_nonneg _ _) (jetWeight_le_one _ _ _))
  have hu : |sc n (-d) + f y| ≤ 2 * sc n (-d) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (sc_pos _ _),two_mul]
    exact add_le_add_right ((hn.signed_le (flight n L y w)).trans (amplitude_le hd n)) _
  have he : (fun x => combined S d n L x w) =
      (fun x => mask n L x w * (sc n (-d) + f x)) := rfl
  rw [dy,he]
  refine (slope_mul hm (hf.const_add (sc n (-d)))).trans ?_
  rw [fderiv_const_add,abs_of_nonneg (mask_mem _ _ _ _).1]
  refine (add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) (mask_mem _ _ _ _).2).trans
      (hr.trans (amplitude_le hd n)))
    (mul_le_mul hu (h n L y w) (norm_nonneg _) (mul_nonneg (by norm_num) (sc_nonneg _ _)))).trans_eq ?_
  ring

/-- Bound on the derivative of the integrated normalised mass in a bounded shell. -/
theorem averaged_slope : ∃ C : ℝ, 0 < C ∧ ∀ {S : Packets} {n}, Ready S n →
    ∀ L y, ‖fderiv ℝ (average (combined S (densityPower true) n L)) y‖ ≤
      C * rate n * bracket y ^ (-(2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := combined_slope
  refine ⟨C * 4096 * Real.pi,by positivity,fun {S n} hn L y => ?_⟩
  rw [(hn.combined_sample _ _).average_derivative]
  have hs (w : Vel) (hw : dy (combined S (densityPower true) n L) y w ≠ 0) : cone n y w :=
    cone_derivative (fun _ h => combined_cone h) hw
  refine (average_angular y (h hn _ (densityPower_upper true) L y) hs).trans ?_
  have he : sc n (-(densityPower true)) * sc n γ^2 ≤ rate n := by
    rw [sc_pow,sc_mul,rate]
    exact sc_le _ (by norm_num [densityPower,γ])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*4096*Real.pi))
    (Real.rpow_nonneg (bracket_pos _).le _))
  exact le_of_eq (by ring)

/-- Spatial factor after both the packet and the centring rescalings. -/
def densityScale (T t : ℝ) (n : ℕ) := sc n 1 * ell T t

/-- Positivity before the focusing time. -/
theorem densityScale_pos (ht : t < T) (n : ℕ) : 0 < densityScale T t n :=
  mul_pos (sc_pos _ _) (ell_pos ht)

/-- Each fixed shell shrinks under this second rescaling. -/
theorem densityScale_zero (T : ℝ) (n : ℕ) :
    Tendsto (fun t => densityScale T t n) (𝓝[<] T) (𝓝 0) := by
  simpa only [densityScale,mul_zero] using (ell_zero T).const_mul (sc n 1)

/-- Continuity of a rescaled derivative for any smooth spatial density. -/
theorem density_derivative_continuous {H : Gas} (hc : ContDiff ℝ ∞ (rho H t))
    (T : ℝ) (i : Fin 3) : Continuous (rescaledDensityDerivative T H i t) := by
  have h : ContDiff ℝ ∞ (fun x => rho H t (ell T t • x)) := hc.comp (contDiff_const_smul _)
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem density_derivative_formula (hn : Ready S n) (hε : 0 < ε)
    (T d t : ℝ) (i : Fin 3) (x : Vel) :
    rescaledDensityDerivative T (cell ε T S d n) i t x =
      fderiv ℝ (average (combined S d n (displacement T t n)))
        (densityScale T t n • x) (densityScale T t n • axis i) := by
  let g := average (combined S d n (displacement T t n))
  let r := densityScale T t n
  have hg : Differentiable ℝ g :=
    (hn.combined_sample _ _).average_smooth.differentiable (by simp)
  have he : (fun y => rho (cell ε T S d n) t (ell T t • y)) = g ∘ (fun y => r • y) := by
    funext y
    rw [rho_cell hε,smul_smul]
    rfl
  rw [rescaledDensityDerivative,he]
  have h := (hg (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  rw [h.fderiv]
  rfl

/-- Pointwise estimate with the critical derivative factor displayed. -/
theorem density_derivative_rate : ∃ C : ℝ, 0 < C ∧ ∀ {S : Packets} {n}, Ready S n →
    ∀ {ε T t}, 0 < ε → t < T → ∀ i x,
      ‖rescaledDensityDerivative T (cell ε T S (densityPower true) n) i t x‖ ≤
        C * rate n * densityScale T t n * bracket (densityScale T t n • x) ^ (-(2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := averaged_slope
  refine ⟨C,hC,fun {S n} hn {ε T t} hε ht i x => ?_⟩
  rw [density_derivative_formula hn hε]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul_of_nonneg (densityScale_pos ht _).le,axis_norm,mul_one]
  exact (mul_le_mul_of_nonneg_right (h hn _ _) (densityScale_pos ht _).le).trans_eq
    (mul_right_comm _ _ _)

end BoltzmannBlowup.Fluid.Pulse
