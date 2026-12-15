module

public import BoltzmannBlowup.ChallengeStatement.Fluid.Main

/-!
# Independent prescription on the open time interval

Remark 2 uses (H) (`eq:profile`) only at positive times, although the
standalone predicates specify spatial representatives also at time zero.
This file deduces the assertions for a target supplied on (0,T) by setting
the initial target and its columns to zero. The fluid initial datum and
the values in the rescaled windows are unchanged.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Registry

open BoltzmannBlowupChallenge

variable {T : ℝ} {u w w' : Field} {dw dw' : Rough.Gradient}

/-- All times sampled by (H) are strictly positive. In particular no
condition on the target at time zero enters the compactness assertion. -/
theorem window_time {r s : ℝ} (hr : r ∈ scaleRange T) (hs : s ∈ profileWindow) :
    T - r^2*s ∈ Ioo 0 T := by
  have hT : 0 < T := Real.sqrt_pos.mp (by linarith [hr.1,hr.2])
  have hsq : (2*r)^2 < (Real.sqrt T)^2 := by
    nlinarith [hr.1,hr.2, Real.sqrt_nonneg T]
  rw [Real.sq_sqrt hT.le] at hsq
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hs.2 (sq_nonneg r)],
    (profile_time hr hs).2⟩

/-- The window maps and terminal lower limit in (H) depend only on
the representatives at times in the open interval. -/
theorem hypothesis_congr (hT : 0 < T) (hw : EqOn w w' (Ioo 0 T))
    (hd : EqOn dw dw' (Ioo 0 T)) (h : Incompressible.Hypothesis T w dw) :
    Incompressible.Hypothesis T w' dw' := by
  obtain ⟨⟨f,hf,hc⟩,hl⟩ := h
  refine ⟨⟨f,fun r s => ?_,hc⟩,hl.trans_eq (liminf_congr ?_)⟩
  · unfold Incompressible.profilePath
    rw [← hw (window_time r.property s.property)]
    exact hf r s
  · filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [hd ht]

/-- Smooth independent targets in Remark 2 need only be given for
positive times. Changing the initial target leaves the flow unchanged. -/
theorem independent_open (hT : 0 < T) (hu : Incompressible.ClassicalFlow 2 T u)
    (hm : ∀ t ∈ Ioo 0 T, Incompressible.MemX (w t))
    (hd : ∀ t ∈ Ioo 0 T, Incompressible.solenoidal (w t))
    (hh : Incompressible.Hypothesis T w (Incompressible.derivative w)) :
    Incompressible.Prescription T u (Function.update w 0 0) := by
  have he : EqOn w (Function.update w 0 0) (Ioo 0 T) :=
    fun _ ht => (Function.update_of_ne ht.1.ne' _ _).symm
  refine independent hT hu ⟨?_,?_,hypothesis_congr hT he ?_ hh⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h,Function.update_self]
      exact memX_zero
    · rw [← he (show t ∈ Ioo 0 T from ⟨h,ht.2⟩)]
      exact hm t ⟨h,ht.2⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h,Function.update_self]
      simp [Incompressible.solenoidal,Incompressible.spatialDerivative]
    · rw [← he (show t ∈ Ioo 0 T from ⟨h,ht.2⟩)]
      exact hd t ⟨h,ht.2⟩
  · intro t ht
    exact congrArg (fun v i => Incompressible.spatialDerivative i v) (he ht)

/-- The same convention works with a chosen weak gradient, with
no regularity or compatibility condition at time zero. -/
theorem weak_open (hT : 0 < T) (hu : Incompressible.ClassicalFlow 2 T u)
    (hm : ∀ t ∈ Ioo 0 T, Incompressible.FiniteX (Incompressible.atTime w dw t))
    (hw : ∀ t ∈ Ioo 0 T, Incompressible.WeakColumns (Incompressible.atTime w dw t))
    (hd : ∀ t ∈ Ioo 0 T, Incompressible.DivFree (Incompressible.atTime w dw t))
    (hh : Incompressible.Hypothesis T w dw) :
    Incompressible.WeakPrescription T u (Function.update w 0 0) (Function.update dw 0 0) := by
  have he : EqOn w (Function.update w 0 0) (Ioo 0 T) :=
    fun _ ht => (Function.update_of_ne ht.1.ne' _ _).symm
  have hg : EqOn dw (Function.update dw 0 0) (Ioo 0 T) :=
    fun _ ht => (Function.update_of_ne ht.1.ne' _ _).symm
  have heq (t : ℝ) (ht : t ∈ Ioo 0 T) :
      Incompressible.atTime (Function.update w 0 0) (Function.update dw 0 0) t =
        Incompressible.atTime w dw t := Prod.ext (he ht).symm (hg ht).symm
  refine weak hT hu ⟨?_,?_,?_,hypothesis_congr hT he hg hh⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h,Incompressible.atTime,Function.update_self,Function.update_self]
      exact ⟨MemLp.zero,fun _ => MemLp.zero⟩
    · rw [heq t ⟨h,ht.2⟩]
      exact hm t ⟨h,ht.2⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h,Incompressible.atTime,Function.update_self,Function.update_self]
      intro i φ _ _
      simp
    · rw [heq t ⟨h,ht.2⟩]
      exact hw t ⟨h,ht.2⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h,Incompressible.atTime,Function.update_self,Function.update_self]
      simp [Incompressible.DivFree]
    · rw [heq t ⟨h,ht.2⟩]
      exact hd t ⟨h,ht.2⟩

end BoltzmannBlowup.Fluid.Registry
