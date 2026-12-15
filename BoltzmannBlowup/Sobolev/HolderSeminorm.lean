module

public import BoltzmannBlowup.Sobolev.HolderFinite
public import BoltzmannBlowup.Sobolev.SpatialHolder
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# The local spatial Hölder seminorm at zero velocity

In Remark 2 (`rem:sobolev`, after (1.4)), take any fixed ball about the
origin in position space. The seminorm `spatialHolderSeminorm` uses the
operator norm of the difference of two spatial Hessians. It is finite
at each time before focusing, but for the constant kernel has infinite
upper limit as the time approaches one. The two positions from the
one-dimensional argument of §2.8 suffice for a lower bound in this ball.

Main declaration `constant_holder_seminorm_loss`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace BoltzmannBlowup

/-- The 3/4-Hölder seminorm of the Hessian of the spatial slice at
velocity zero on the open ball of radius `R` about the origin. -/
def spatialHolderSeminorm (f : Gas) (R t : ℝ) : ℝ≥0∞ :=
  sSup {c | ∃ x y : Vel, ‖x‖ < R ∧ ‖y‖ < R ∧ x ≠ y ∧
    c = ENNReal.ofReal (‖iteratedFDeriv ℝ 2 (fun z : Vel => f t z 0) x -
        iteratedFDeriv ℝ 2 (fun z : Vel => f t z 0) y‖ / ‖x - y‖ ^ (3 / 4 : ℝ))}

variable {k : Kernel} {d R t : ℝ} {f : Gas}

/-- Smoothness before the focus gives a finite seminorm on each such ball. -/
theorem FocusingSolution.spatialHolderSeminorm_lt_top (hf : FocusingSolution k d f)
    (ht : t ∈ Ico (0 : ℝ) 1) (hR : 0 < R) : spatialHolderSeminorm f R t < ⊤ := by
  obtain ⟨M, -, hM⟩ := hf.spatial_holder_bounded ht hR
  have h : spatialHolderSeminorm f R t ≤ ENNReal.ofReal M := by
    unfold spatialHolderSeminorm
    apply sSup_le
    rintro _ ⟨x, y, hx, hy, hne, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hM x y hx hy hne)
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- Arbitrarily large quotients on the axis force the full seminorm to
have infinite upper limit on every fixed spatial ball. -/
theorem FocusingSolution.spatialHolderSeminorm_limsup (hf : FocusingSolution k d f)
    (hb : HolderBreakdown f) (hR : 0 < R) :
    limsup (spatialHolderSeminorm f R) (𝓝[<] (1 : ℝ)) = ⊤ := by
  rw [← top_le_iff, ← forall_lt_iff_le]
  intro b hb'
  obtain ⟨z, hbz, hz⟩ := exists_between hb'
  refine hbz.trans_le (le_limsup_of_frequently_le' ?_)
  refine (nhdsLT_basis (1 : ℝ)).frequently_iff.mpr ?_
  intro a ha
  obtain ⟨u, hu, -, x, y, hx, hy, hne, hxy⟩ :=
    hf.spatial_holder_unbounded hb (min R (1 - a)) (lt_min hR (sub_pos.mpr ha)) z.toReal
  have hau : a < u := by linarith only [hu.1, min_le_right R (1 - a)]
  refine ⟨u, ⟨hau, hu.2⟩, ((ENNReal.lt_ofReal_iff_toReal_lt hz.ne).mpr hxy).le.trans ?_⟩
  unfold spatialHolderSeminorm
  apply le_sSup
  exact ⟨x, y, hx.trans_le (min_le_left _ _), hy.trans_le (min_le_left _ _), hne, rfl⟩

/-- Constant-kernel example of Remark 2. On every fixed spatial ball the
Hölder seminorm at velocity zero becomes unbounded from finite values. -/
theorem constant_holder_seminorm_loss (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hR : 0 < R) :
    (∀ t ∈ Ico (0 : ℝ) 1, spatialHolderSeminorm (focused Kernel.constant d) R t < ⊤) ∧
    limsup (spatialHolderSeminorm (focused Kernel.constant d) R) (𝓝[<] (1 : ℝ)) = ⊤ := by
  have hf := focused_solution Kernel.constant hd hs
  exact ⟨fun _ ht => hf.spatialHolderSeminorm_lt_top ht hR,
    hf.spatialHolderSeminorm_limsup (constant_kernel_blowup hd hs).1 hR⟩

end BoltzmannBlowup
