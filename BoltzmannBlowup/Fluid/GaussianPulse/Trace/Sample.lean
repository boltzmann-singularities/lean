module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Lower

/-!
# Central moment of a single normalized shell

Section 3, `eq:pulse`. The change v = velocity(ε,n) w absorbs
the entire velocity volume into the packet. The remaining size at
moment order m is ε^m times a dyadic power with exponent (1+κ)m−d.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {ε T d m τ : ℝ} {n N : ℕ} {S : Packets}

/-- One moment integrand after the physical velocity substitution. -/
def sample (ε T : ℝ) (S : Packets) (d m τ : ℝ) (n : ℕ) (w : Vel) : ℝ :=
  velocity ε n ^ 3 *
    weighted m (shell ε T S d n) (T-τ) (velocity ε n • w)

/-- Central kernel after inserting the two flight scales. -/
def profileAt (τ : ℝ) (n : ℕ) (w : Vel) : ℝ :=
  center (ratio axialPower τ n) (ratio velocityPower τ n) w

/-- Size of the positive comparison sample after changing physical velocity. -/
def mainTerm (ε d m τ : ℝ) (n : ℕ) (w : Vel) : ℝ :=
  ε ^ m * sc n (growth d m) * ‖w‖ ^ m * profileAt τ n w

private theorem chart_center (hε : 0 < ε) (T τ : ℝ) (n : ℕ) (w : Vel) :
    chart ε T n (T-τ) 0 (velocity ε n • w) =
      (0 + clock T (T-τ) n • (speed n • w),speed n • w) := by
  have he : velocity ε n • w = (ε / radius n) • (speed n • w) := by
    rw [smul_smul,div_mul_eq_mul_div,velocity_eq]
  rw [he,change_chart hε,smul_zero]

private theorem weighted_scale (hε : 0 < ε) (d m : ℝ) (n : ℕ) :
    velocity ε n ^ m * sc n (-d) = ε ^ m * sc n (growth d m) := by
  rw [velocity,Real.mul_rpow hε.le (sc_nonneg _ _),sc_rpow,mul_assoc,sc_mul,
    growth,velocityPower,sub_eq_add_neg]

private theorem comparison_eq (hε : 0 < ε) (T d m τ : ℝ) (n : ℕ) (w : Vel) :
    velocity ε n ^ 3 * (‖velocity ε n • w‖ ^ m *
      ((radius n / ε)^3 * positivePart d n (chart ε T n (T-τ) 0 (velocity ε n • w)))) =
        mainTerm ε d m τ n w := by
  have hv := velocity_pos hε n
  rw [chart_center hε,Paired.kernel_eq,kernel_center,
    norm_smul_of_nonneg hv.le,Real.mul_rpow hv.le (norm_nonneg _),mainTerm,profileAt,
    ← weighted_scale hε,← mul_assoc ((radius n / ε)^3),Tail.height hε]
  field_simp

/-- Each actual shell is between two fixed multiples of the normalized
positive kernel, including off the support of the velocity cutoff. -/
theorem sample_compare (hN : Tail.Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (T m τ : ℝ) (w : Vel) :
    mainTerm ε d m τ n w / 2 ≤ sample ε T S d m τ n w ∧
      sample ε T S d m τ n w ≤ 2 * mainTerm ε d m τ n w := by
  have hv := velocity_pos hε n
  have hr := radius_pos n
  let p := chart ε T n (T-τ) 0 (velocity ε n • w)
  let K := velocity ε n ^ 3 * ‖velocity ε n • w‖ ^ m * (radius n / ε)^3
  have hK : 0 ≤ K := by unfold K;positivity
  have he : sample ε T S d m τ n w = K * profile S d n p := by
    unfold sample weighted shell p K
    ring
  have hp : mainTerm ε d m τ n w = K * positivePart d n p := by
    rw [← comparison_eq hε T]
    unfold p K
    ring
  obtain ⟨hl,hu⟩ := hN.compare n hn p
  rw [he,hp,mul_div_assoc,mul_left_comm 2 K]
  exact ⟨mul_le_mul_of_nonneg_left hl hK,mul_le_mul_of_nonneg_left hu hK⟩

private theorem continuous_slice {F : Vel → Vel → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (F 0) := hf.comp (continuous_const.prodMk continuous_id)

/-- Every moment of one shell is integrable by its velocity support. -/
theorem term_integrable (hK : (S.P n).K₀ ≤ speed n) (hε : 0 < ε) (hm : 0 ≤ m)
    (T d t : ℝ) : Integrable (weighted m (shell ε T S d n) t) := by
  have hc : Continuous (Function.uncurry (shell ε T S d n t)) :=
    (shell_smooth hK ε T d t).continuous
  have hw : Continuous (fun v : Vel => ‖v‖^m) :=
    continuous_norm.rpow_const (fun _ => Or.inr hm)
  have hs := continuous_slice hc
  refine (hw.mul hs).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0:Vel) (4 * velocity ε n)) ?_)
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  exact not_ne_iff.mp fun h => hv (shell_velocity_support hε hK (right_ne_zero_of_mul h)).2

/-- Integrability of the sample on the fixed normalized velocity space. -/
theorem sample_integrable (hK : (S.P n).K₀ ≤ speed n) (hε : 0 < ε) (hm : 0 ≤ m)
    (T d τ : ℝ) : Integrable (sample ε T S d m τ n) :=
  ((term_integrable hK hε hm T d (T-τ)).comp_smul (velocity_pos hε n).ne').const_mul _

/-- Exact integral of the normalized sample. -/
theorem integral_sample (hε : 0 < ε) (T : ℝ) (S : Packets) (d m τ : ℝ) (n : ℕ) :
    (∫ w, sample ε T S d m τ n w) = terms ε T S d m τ n := by
  unfold terms moment sample
  have hv := velocity_pos hε n
  rw [integral_const_mul,integral_scale hv,smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity : velocity ε n ^ 3 ≠ 0)]

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
