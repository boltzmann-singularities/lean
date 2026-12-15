module

public import BoltzmannBlowup.Fluid.FocusTrace.Pulse
public import BoltzmannBlowup.Fluid.PhasePulse.Main

/-!
# A single incoming pulse for all the estimates

In §3 (`eq:pulse`, `eq:free` and `eq:data`), choose the packets and
a lower cutoff once. The same pulse has the weighted phase gradient
bounds, the divergent first moment of the spatial supremum from §1,
and the terminal velocity moments used with `eq:diff` in §6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

/-- The actual incoming population, with its representation by the
packets of §3. We retain a fixed positive velocity improvement for
the estimates used after the choice of the thermal amplitude. -/
structure Incoming (ε T : ℝ) (w : Field) (b : Bool) (δ : ℝ) (H : Gas) : Prop
    extends Pulse.Output ε T w b δ H where
  /-- Both weighted integrals and all six derivatives in (3.6). -/
  data : PhasePulse.Data ε T δ (1/512) b H
  /-- The lower cutoff and the uniform estimates up to any finite upper cutoff. -/
  representation : ∃ S : Pulse.Packets, Pulse.Tracks T w S ∧ Pulse.Slow S ∧
    ∃ N, Pulse.ReadyFrom S N ∧
    H = Pulse.pulse ε T S (Pulse.densityPower b) N ∧
      ∀ J, PhasePulse.Data ε T δ (1/512) b (Pulse.cut ε T S (Pulse.densityPower b) N J)
  /-- First velocity moment of the spatial peak at time zero. -/
  peak : peakMoment (H 0) = ⊤
  /-- Terminal behaviour of the absolute velocity moments. -/
  origin : FocusTrace.Observed T b H

/-- The estimates hold simultaneously because each applies to every
sufficiently late tail of the same packets. -/
theorem exists_incoming {ε T δ : ℝ} {w : Field} (hε : 0 < ε) (hT : 0 < T)
    (hw : Profile T w) (b : Bool) (hδ : 0 < δ) :
    ∃ H, Incoming ε T w b δ H := by
  obtain ⟨S,hS,hslow⟩ := Pulse.exists_slow_packets Lift.approximation hT hw
  have ht := PhasePulse.eventually_output hS hε hT hw b
    (show (0:ℝ) < 1/512 by norm_num) (by norm_num) hδ
  obtain ⟨N,⟨ho,hd,hc⟩,hr⟩ := (ht.and S.ready_from).exists
  exact ⟨_,ho,hd,⟨S,hS,hslow,N,hr,rfl,hc⟩,hr.peak hε T (Pulse.densityPower_upper _),
    FocusTrace.observed hr hε T b⟩

end BoltzmannBlowup.Fluid
