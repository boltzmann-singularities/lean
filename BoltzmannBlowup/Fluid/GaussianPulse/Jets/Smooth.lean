module

public import BoltzmannBlowup.Fluid.GaussianPulse.Scale

/-!
# Smoothness and support of the Gaussian shells

In `eq:pulse` (3.4) the angular factors are singular at zero velocity.
The cutoff removes a whole neighbourhood of zero. This proves
`profile_smooth` and `shell_smooth`. The same annulus contains
the support of every derivative, including the phase derivatives in
the proof of `eq:data` (3.6).
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {ε T d t : ℝ} {S : Packets} {n : ℕ} {p : Phase} {x v y z : Vel}

/-- Support of the positive population in packet variables. -/
theorem correction_support (h : correction d n p ≠ 0) :
    speed n / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 4 * speed n :=
  ζ_support (right_ne_zero_of_mul (left_ne_zero_of_mul h))

/-- The angular factors are smooth away from zero velocity. -/
theorem shape_contDiffAt (n : ℕ) (h : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (shape n)) p := by
  have hh : ContDiffAt ℝ ∞ (fun a : Phase => ⟪a.1,a.2⟫) p :=
    contDiff_fst.contDiffAt.inner ℝ contDiff_snd.contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun a : Phase => ‖a.2‖) p := contDiff_snd.contDiffAt.norm ℝ h
  have hv : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have ht : ContDiffAt ℝ ∞ (fun a : Phase => transverse a.2 a.1) p :=
    contDiff_fst.contDiffAt.sub ((hh.div (hn.pow 2) (pow_ne_zero 2 hv)).smul
      contDiff_snd.contDiffAt)
  have ha : ContDiffAt ℝ ∞ (fun a : Phase => axial a.2 a.1 / axialScale n) p :=
    (hh.div hn hv).div contDiffAt_const (sc_pos _ _).ne'
  have hi : ContDiffAt ℝ ∞ (fun a : Phase => (1+‖transverse a.2 a.1‖^2)^12) p :=
    (contDiffAt_const.add (ht.norm_sq ℝ)).pow _
  have hj : ContDiffAt ℝ ∞ (fun a : Phase => (1+(axial a.2 a.1 / axialScale n)^2)^12) p :=
    (contDiffAt_const.add (ha.pow 2)).pow _
  exact (hi.inv (by positivity)).mul (hj.inv (by positivity))

/-- The cutoff removes the angular singularity before differentiation. -/
theorem correction_smooth (d : ℝ) (n : ℕ) : ContDiff ℝ ∞ (correction d n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  by_cases h : a.2 = 0
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have hs := speed_pos n
    have ho : IsOpen {p : Phase | ‖p.2‖ < speed n / 2} :=
      isOpen_lt continuous_snd.norm continuous_const
    filter_upwards [ho.mem_nhds (show ‖a.2‖ < speed n / 2 by rw [h,norm_zero]; positivity)]
      with p hp
    exact Classical.byContradiction fun hn => (not_le.mpr hp) (correction_support hn).1
  have hz : ContDiffAt ℝ ∞ (fun p : Phase => ζ (‖p.2‖ / speed n)) a :=
    ζ_smooth.contDiffAt.comp a ((contDiff_snd.contDiffAt.norm ℝ h).div
      contDiffAt_const (sc_pos _ _).ne')
  exact (contDiffAt_const.mul hz).mul (shape_contDiffAt n h)

/-- Smoothness of the Gaussian in packet coordinates. -/
theorem gaussian_smooth (n : ℕ) : ContDiff ℝ ∞ (gaussian n) :=
  ((contDiff_id.const_smul (radius n)).norm_sq ℝ).neg.exp

/-- The positive summand is smooth at every scale. -/
theorem positivePart_smooth (d : ℝ) (n : ℕ) : ContDiff ℝ ∞ (positivePart d n) :=
  ((gaussian_smooth n).comp contDiff_fst).mul (correction_smooth d n)

/-- The signed term is smooth at admissible scales. -/
theorem signedPart_smooth (hn : (S.P n).K₀ ≤ speed n) :
    ContDiff ℝ ∞ (signedPart S n) :=
  ((gaussian_smooth n).comp contDiff_fst).mul ((S.P n).A_smooth _ hn)

/-- Smoothness of a Gaussian packet in both variables. -/
theorem profile_smooth (hn : (S.P n).K₀ ≤ speed n) (d : ℝ) :
    ContDiff ℝ ∞ (profile S d n) := (signedPart_smooth hn).add (positivePart_smooth d n)

/-- Smoothness in physical position and velocity at every time. -/
theorem shell_smooth (hn : (S.P n).K₀ ≤ speed n) (ε T d t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (shell ε T S d n t)) :=
  contDiff_const.mul ((profile_smooth hn d).comp (chart_smooth ε T n t))

/-- Both terms vanish outside the same enlarged annulus. -/
theorem profile_support (hn : (S.P n).K₀ ≤ speed n) (h : profile S d n p ≠ 0) :
    speed n / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 4 * speed n := by
  by_cases hs : signedPart S n p = 0
  · rw [profile,hs,zero_add] at h
    exact correction_support (right_ne_zero_of_mul h)
  obtain ⟨hl,hu⟩ := (S.P n).support _ hn p.1 p.2 (right_ne_zero_of_mul hs)
  have hp := speed_pos n
  constructor <;> linarith

/-- Spatial derivatives have the same annular support. -/
theorem profile_spatial_support (hn : (S.P n).K₀ ≤ speed n) {j : ℕ}
    (h : iteratedFDeriv ℝ j (fun a => profile S d n (a,z)) y ≠ 0) :
    speed n / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4 * speed n := by
  by_contra hh
  have he : (fun a => profile S d n (a,z)) =ᶠ[𝓝 y] 0 := by
    exact Eventually.of_forall fun a => Classical.byContradiction fun a' =>
      hh (profile_support hn (p := (a,z)) a')
  exact h (jet_zero he j)

/-- Support of the physical shell. -/
theorem shell_velocity_support (hε : 0 < ε) (hn : (S.P n).K₀ ≤ speed n)
    (h : shell ε T S d n t x v ≠ 0) :
    velocity ε n / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * velocity ε n := by
  have hs := profile_support hn (right_ne_zero_of_mul h)
  have hr : 0 < sc n (-1) / ε := div_pos (sc_pos _ _) hε
  have he : sc n (-1) / ε * velocity ε n = speed n := by
    rw [velocity,← mul_assoc,div_mul_cancel₀ _ hε.ne',sc_mul,neg_add_cancel_left,speed]
  simp only [chart,norm_smul_of_nonneg hr.le,← he] at hs
  constructor
  · exact (mul_le_mul_iff_right₀ hr).mp (by linarith only [hs.1])
  · exact (mul_le_mul_iff_right₀ hr).mp (by linarith only [hs.2])

/-- Annular velocity support for every physical phase derivative. -/
theorem shell_jet_support (hε : 0 < ε) (hn : (S.P n).K₀ ≤ speed n) {j : ℕ}
    (h : iteratedFDeriv ℝ j (Function.uncurry (shell ε T S d n t)) (x,v) ≠ 0) :
    velocity ε n / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * velocity ε n := by
  let s := {p : Phase | ‖p.2‖ ∈ Icc (velocity ε n / 2) (4 * velocity ε n)}
  have hc : IsClosed s := isClosed_Icc.preimage continuous_snd.norm
  by_contra hh
  have he : Function.uncurry (shell ε T S d n t) =ᶠ[𝓝 (x,v)] 0 := by
    filter_upwards [hc.isOpen_compl.mem_nhds (show (x,v) ∈ sᶜ from hh)] with p hp
    exact Classical.byContradiction fun h' =>
      hp (shell_velocity_support (x := p.1) (v := p.2) (T := T) (d := d) (t := t) hε hn h')
  exact h (jet_zero he j)

end BoltzmannBlowup.Fluid.GaussianPulse
