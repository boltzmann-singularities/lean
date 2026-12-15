module

public import BoltzmannBlowup.Fluid.Classical.Calculus
public import BoltzmannBlowup.Fluid.Classical.Similarity

/-!
# The finite transformations behind the commuting derivatives

Section 5, `eq:control`. A motion acts on velocities by a smooth family
of similarities through the identity. A view also records a smooth
position map. The pullback includes the cubic Jacobian. This formulation
covers both ordinary derivatives and derivatives commuting with flight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- A smooth moving position and velocity frame. -/
structure View extends Motion where
  /-- Common position in the two collision inputs. -/
  x : Phase → Vel
  /-- Smooth dependence on the parameter. -/
  smoothx : ContDiff ℝ ∞ x

/-- Similarity action on velocities. -/
def Motion.vel (a : Motion) (w : Vel) (p : Phase) := a.A p w + a.b p

/-- Simultaneous action on phase space. -/
def View.point (a : View) (w : Vel) (p : Phase) : Phase := (a.x p, a.vel w p)

/-- Pullback of a phase function including the cubic Jacobian. -/
def View.pull (a : View) (f : Phase → ℝ) (w : Vel) (p : Phase) :=
  a.r p ^ 3 * f (a.point w p)

/-- The ordinary velocity translation. -/
def translation : Motion where
  A _ := ContinuousLinearMap.id ℝ Vel
  b := Prod.snd
  r _ := 1
  smoothA := contDiff_const
  smoothb := contDiff_snd
  smoothr := contDiff_const
  pos _ := one_pos
  similar _ := ⟨LinearIsometryEquiv.refl ℝ Vel, fun w => by simp⟩
  A_zero := rfl
  b_zero := rfl
  r_zero := rfl

/-- Ordinary phase translations about the position `x`. -/
def ordinary (x : Vel) : View where
  toMotion := translation
  x p := x + p.1
  smoothx := contDiff_const.add contDiff_fst

/-- The family commuting with free transport, at fixed time and position. -/
def moving (a : Motion) (ε T t : ℝ) (x : Vel) : View where
  toMotion := a
  x p := a.A p x - ((T-t)/ε) • a.b p
  smoothx := (a.smoothA.clm_apply contDiff_const).sub ((show ContDiff ℝ ∞ (fun _ : Phase => (T-t)/ε) from contDiff_const).smul a.smoothb)

/-- Identification of the ordinary pullback. -/
theorem ordinary_pull (x v : Vel) (f : Phase → ℝ) :
    (ordinary x).pull f v = fun p => f ((x,v) + p) := by
  funext p
  change 1 ^ 3 * f (x + p.1, v + p.2) = _
  rw [one_pow, one_mul]
  rfl

/-- The ordinary pullback recovers the full phase derivatives. -/
theorem ordinary_jet (x v : Vel) (f : Phase → ℝ) (m : ℕ) :
    iteratedFDeriv ℝ m ((ordinary x).pull f v) 0 = iteratedFDeriv ℝ m f (x,v) := by
  rw [ordinary_pull, iteratedFDeriv_comp_add_left, add_zero]

namespace View

variable (a : View)

/-- Smoothness of the parameter-dependent arguments. -/
theorem smooth_point (w : Vel) : ContDiff ℝ ∞ (a.point w) :=
  a.smoothx.prodMk ((a.smoothA.clm_apply contDiff_const).add a.smoothb)

/-- Smoothness of the pullback. -/
theorem smooth_pull {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (w : Vel) :
    ContDiff ℝ ∞ (a.pull f w) := (a.smoothr.pow 3).mul (hf.comp (a.smooth_point w))

/-- Continuity of a pullback at fixed parameter as a function of input velocity. -/
theorem continuous_pull {f : Phase → ℝ} (hf : Continuous f) (p : Phase) :
    Continuous (fun w => a.pull f w p) := by
  unfold pull point Motion.vel
  fun_prop

/-- At zero parameter the pullback simply evaluates the original phase function. -/
theorem pull_zero (f : Phase → ℝ) (w : Vel) : a.pull f w 0 = f (a.x 0,w) := by
  simp [pull, point, Motion.vel, a.A_zero, a.b_zero, a.r_zero]

/-- Pulling back the pair integral is the pair integral of the pullbacks. -/
theorem pull_pair (d : Bool) (f : Phase → ℝ) (v : Vel) :
    a.pull (fun z => pair d (fun w => f (z.1,w)) z.2) v =
      fun p => pair d (fun w => a.pull f w p) v := by
  funext p
  obtain ⟨O,h⟩ := a.similar p
  simp only [pull, point, Motion.vel, h]
  exact pair_similarity O d (a.pos p) (a.b p) (fun w => f (a.x p,w)) v

/-- The signed collision pullback as a difference of pair integrals. -/
theorem pull_Q (f : Phase → ℝ) (v : Vel) :
    a.pull (fun z => Q (fun w => f (z.1,w)) (fun w => f (z.1,w)) z.2) v =
      (fun p => pair true (fun w => a.pull f w p) v) -
        (fun p => pair false (fun w => a.pull f w p) v) := by
  rw [← a.pull_pair, ← a.pull_pair]
  funext p
  simp only [pull, collision, Pi.sub_apply, mul_sub]

end View
end BoltzmannBlowup.Fluid.Classical
