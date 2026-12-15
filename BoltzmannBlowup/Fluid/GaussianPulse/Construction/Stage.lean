module

public import BoltzmannBlowup.Fluid.GaussianPulse.Construction.Realization
public import BoltzmannBlowup.Fluid.GaussianPulse.Closeness.Main

/-!
# Choosing the two pulses and the smooth comparison

In (5.1) (`eq:datum`) first choose the pulse size, then its lower
cutoff and finally the scalar temperature. The selected density equals one
at the origin on the bounded branch. The moment error in (3.6) can also be
made smaller than the tolerance at the parabolic stage.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open BoltzmannBlowup.Fluid.Regular Parabolic

variable {T ε η : ℝ} {u w : Field} {P : Packets} {ψ : Vel → ℝ}

/-- Conditions to retain while choosing a temperature for the bounded branch.
The size of the pulse and the chosen dyadic level are independent of the
trial temperature. -/
def Suitable (ε T η : ℝ) (w : Field) (P : Packets) (b : Bool) (n : ℕ)
    (δ : ℝ) (H : Gas) : Prop :=
  Pulse.Bounds ε T δ b H ∧ Realizes ε T η w b H ∧
  ∃ N ≥ n, H = series ε T P (exponent b) N ∧ CompatibleCuts ε T δ P b N ∧
    PhasePulse.Data ε T (accuracy n / 2) (1/512) b H ∧
    ∀ J, PhasePulse.Data ε T (accuracy n / 2) (1/512) b (segment ε T P (exponent b) N J)

/-- A single lower cutoff achieves the moment, current and pointwise estimates. -/
theorem suitable (hε : 0 < ε) (hT : 0 < T) (hw : Profile T w) (hP : Slow P)
    (hp : Tracks T w P) (b : Bool)
    (hr : ∀ᶠ N in atTop, Realizes ε T η w b (series ε T P (exponent b) N)) (n : ℕ) :
    ∀ δ > (0:ℝ), ∃ H : Gas, Suitable ε T η w P b n δ H ∧
      Pulse.Bounds ε T δ b H ∧ peakMoment (H 0) = ⊤ := by
  intro δ hδ
  have h₁ := eventually_data hP hε hT b
    (show (0:ℝ) < 1/512 by norm_num) (by norm_num) (half_pos (accuracy_pos n))
  obtain ⟨N,hh,hk,hb,hp,hc,hd⟩ := (hr.and ((eventually_ge_atTop n).and
      ((eventually_bounds hP hε hT b hδ).and ((peak hP hε T b).and
        ((compatible_cuts hε hT hw hP hp b hδ).and h₁))))).exists
  exact ⟨_,⟨hb.1,hh,N,hk,rfl,hc,hd⟩,hb.1,hp⟩

/-- Both singular branches and the regular continuation at any fixed
parabolic stage, for every sufficiently small Knudsen number. -/
theorem eventual_scale (hT : 0 < T) (hu : NS T u) (hw : Profile T w)
    (hψ : Thermal.Seed ψ) (hP : Slow P) (hp : Tracks T w P) (n : ℕ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ G, AtScale e T u w ψ P n G := by
  obtain ⟨p,hp'⟩ := Parabolic.extend hT hu n
  have ht : S T n ∈ Ico 0 T := ⟨(S_pos hT n).le,S_lt hT n⟩
  have h₀ : (0:ℝ) ∈ Icc 0 (U T n) := ⟨le_rfl,(hT.trans (U_gt hT n)).le⟩
  have hcont : Continuous (rescaled u n 0) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => ((hp'.velocity i).smooth 0 h₀).continuous)
  obtain ⟨η,hη,hreal⟩ := eventually_realizes hT hw hP hp
  obtain ⟨θ,hh,hθ,hm,C,hC,hbg⟩ :=
    background_close hT (U_gt hT n) hp' hψ (accuracy_pos n) hη
  filter_upwards [self_mem_nhdsWithin,hbg,hreal] with e he h hr
  obtain ⟨G,hprep,hsmall,hG,hclose⟩ := h
  have hU := U_gt hT n
  refine ⟨G,⟨θ,hh,hθ,hm,C,hC,hsmall,hprep⟩,hG,fun b => ?_,through_zero he hT hU ht.2 hcont hG⟩
  obtain ⟨B,c,δ,a,H,F,hB,hc,hd,ha,hgood,hlim,hall,hF,hs,hheavy,hzero,hfocus⟩ :=
    choose_perturbation_of he hT hU.le (U_le T n) ht hG b
      (suitable he hT hw hP hp b (hr b) n)
  obtain ⟨hH,hworks,N,hN,rfl,hcuts,hdata,hcut⟩ := hgood
  refine ⟨F,hworks hU (U_le T n) ht.2 hB hc hd hcont hG ha hH hF hs hheavy hfocus ?_,
    a,ha,accuracy n/2,⟨half_pos (accuracy_pos n),half_lt_self (accuracy_pos n)⟩,
    N,hN,hs,hzero,hdata,hcut,hcuts hU.le (U_le T n) hB hc hG ha hall hF,fun x v => ?_⟩
  · rintro rfl t htime
    exact hclose hB.le hd.le hlim ha hF t ⟨htime.1,htime.2.le.trans hU.le⟩ 0
  · rw [hF.initial,hprep.initial_eq a ha,hθ]

end BoltzmannBlowup.Fluid.GaussianPulse
