module

public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Bounds
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Main

/-!
# Rates for the actual value and all phase derivatives

Section 3.4, `eq:data`. Apply the Taylor jet bounds of the Gaussian
construction to both geometric estimates. In particular, the integral
of the value costs r^(3+d) B (K/r)^2, while the full phase gradient
costs r^(2+d) B (K/r)^(7/4).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Gain

variable {ε T t d η δ B A C : ℝ} {n N : ℕ} {S : Packets} {x y v z : Vel}

namespace Data

/-- Operator norm of an arbitrary phase jet of one physical shell. -/
def jet (j : ℕ) (ε T : ℝ) (S : Packets) (d : ℝ) (n : ℕ) : Gas :=
  fun t x v => ‖iteratedFDeriv ℝ j (Function.uncurry (shell ε T S d n t)) (x,v)‖

/-- The printed profile estimate implies the inputs to both geometric
summations, for any fixed order of phase differentiation. -/
theorem jet_profile (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128) (j : ℕ) :
    Profile ε T ((j:ℝ)-d) (Icc 0 T) (jet j ε T S d) := by
  obtain ⟨C,hC,hc⟩ := shell_jet hS hε hT hd j
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,GaussianPulse.admissible S] with n hn hK t ht
  refine ⟨mul_nonneg hC.le (sc_nonneg ..),
    ((shell_smooth hK ε T d t).continuous_iteratedFDeriv (m := j) (by simp)).norm,?_⟩
  intro x v hv
  have hs := shell_jet_support hε hK
    (show iteratedFDeriv ℝ j (Function.uncurry (shell ε T S d n t)) (x,v) ≠ 0
      from norm_ne_zero_iff.mp hv)
  refine ⟨hs.1,hs.2,?_⟩
  rw [jet,abs_norm]
  refine (hn t ht x v).trans ?_
  have hg : Real.exp (-‖Y ε T t x v‖^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := sq_nonneg ‖Y ε T t x v‖
    linarith)
  have hV := bracket_pos v
  have ha := sc_pos n ((j:ℝ)-d)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hg)
    (by unfold profile12;positivity)

/-- The spatially transported shell value has the required bound
at every real time, since the chart is stationary. -/
theorem value_profile (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128) :
    Profile ε T (0-d) univ (shell ε T S d) := by
  obtain ⟨C,hC,hc⟩ := jet_profile hS hε hT hd 0
  simp only [Nat.cast_zero] at hc
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,GaussianPulse.admissible S] with n hn hK t _
  have h₀ := hn 0 ⟨le_rfl,hT.le⟩
  have hj : jet 0 ε T S d n 0 = fun x v => |shell ε T S d n 0 x v| := by
    funext x v
    rw [jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    rfl
  rw [hj] at h₀
  refine ⟨h₀.nonneg,(shell_smooth hK ε T d t).continuous,?_⟩
  intro x v hx
  have he : shell ε T S d n t x v =
      shell ε T S d n 0 (freeX ε (-t) x v) v := by rw [shell,shell,chart_free ε T n t]
  rw [he,chart_free ε T n t]
  rw [he] at hx
  simpa only [abs_abs] using h₀.bound _ _ (abs_ne_zero.mpr hx)

/-- For the first derivative use the full operator norm of the
Fréchet derivative on phase space. -/
theorem gradient_profile (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128) :
    Profile ε T (1-d) (Icc 0 T) (fun n => PhasePulse.derivative (shell ε T S d n)) := by
  have he : jet 1 ε T S d = (fun n => PhasePulse.derivative (shell ε T S d n)) := by
    funext n t x v
    rw [jet,PhasePulse.derivative,norm_iteratedFDeriv_one]
  simpa only [Nat.cast_one,he] using jet_profile hS hε hT hd 1

end Data

/-- The geometric rate of each phase jet relative to an arbitrary
narrow profile, with no velocity-integrability restriction. -/
theorem shell_narrow_rate (hS : Slow S) (hε : 0 < ε) (hT : 0 < T)
    (hd : d ≤ 1/128) (j : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x v,
      ‖iteratedFDeriv ℝ j (Function.uncurry (shell ε T S d n t)) (x,v)‖ ≤
        C * sc n ((j:ℝ)-d+(1+speedPower)*(m-3)) * narrow ε T m t x v := by
  simpa only [Data.jet,abs_norm,Data.relative] using
    (Data.jet_profile hS hε hT hd j).narrow_rate hε hm

/-- The geometric rate of each phase jet in any velocity moment,
in the original packet variables of the manuscript. -/
theorem shell_moment_rate (hS : Slow S) (hε : 0 < ε) (hT : 0 < T)
    (hd : d ≤ 1/128) (j : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      Integrable (phaseWeight m (Data.jet j ε T S d n t)) (volume.prod volume) ∧
      phaseNorm m (Data.jet j ε T S d n t) ≤
        C * (radius n ^ (3+d-j) * axialScale n * (speed n / radius n) ^ m) := by
  simpa only [Data.weighted_eq,show 3-((j:ℝ)-d) = 3+d-j by ring] using
    (Data.jet_profile hS hε hT hd j).moment_rate hε hm

/-- The two literal shell estimates in (3.6), for the value and for
the Euclidean norm of the six-component phase gradient. -/
theorem shell_moments (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      Integrable (phaseWeight 2 (shell ε T S d n t)) (volume.prod volume) ∧
      phaseNorm 2 (shell ε T S d n t) ≤
        C * (radius n ^ (3+d) * axialScale n * (speed n / radius n) ^ 2) ∧
      Integrable (phaseWeight (7/4) (PhasePulse.gradient (shell ε T S d n) t))
        (volume.prod volume) ∧
      phaseNorm (7/4) (PhasePulse.gradient (shell ε T S d n) t) ≤
        C * (radius n ^ (2+d) * axialScale n * (speed n / radius n) ^ ((7:ℝ)/4)) := by
  obtain ⟨A,hA,ha⟩ := (Data.value_profile hS hε hT hd).moment_rate hε (m := 2) zero_le_two
  obtain ⟨B,hB,hb⟩ := (Data.gradient_profile hS hε hT hd).moment_rate hε
    (m := 7/4) (by norm_num)
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  filter_upwards [ha,hb,GaussianPulse.admissible S] with n hn hm hk t ht
  obtain ⟨hi,hv⟩ := hn t (mem_univ _)
  obtain ⟨hj,hg⟩ := hm t ht
  have hc := PhasePulse.gradient_continuous (shell_smooth hk ε T d t)
  have hle (p : Phase) :
      phaseWeight (7/4) (PhasePulse.gradient (shell ε T S d n) t) p ≤
        phaseWeight (7/4) (PhasePulse.derivative (shell ε T S d n) t) p := by
    unfold phaseWeight
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (bracket_pos _).le _)
    rw [abs_of_nonneg (show 0 ≤ PhasePulse.gradient (shell ε T S d n) t p.1 p.2
      from Real.sqrt_nonneg _)]
    exact (PhasePulse.gradient_le_derivative ..).trans (le_abs_self _)
  have hgi := hj.mono' (phase_continuous hc (7/4)).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (phase_nonneg ..)];exact hle p)
  refine ⟨hi,hv.trans ?_,hgi,(integral_mono hgi hj hle).trans (hg.trans ?_)⟩
  · refine (mul_le_mul_of_nonneg_right (le_max_left A B) (sc_nonneg ..)).trans_eq ?_
    rw [Data.weighted_eq,zero_sub,sub_neg_eq_add,Real.rpow_ofNat]
  · refine (mul_le_mul_of_nonneg_right (le_max_right A B) (sc_nonneg ..)).trans_eq ?_
    rw [Data.weighted_eq,show (3:ℝ)-(1-d) = 2+d by ring]

end BoltzmannBlowup.Fluid.GaussianPulse
