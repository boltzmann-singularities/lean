module

public import BoltzmannBlowup.Fluid.Regular.FamilyRules
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Recovering the physical time derivative

In `sec:regular` we first know the derivative of the solution along
free trajectories. At a fixed phase point, varying the flight time and
the starting position independently gives two continuous partial
derivatives. Restricting to their diagonal recovers the Eulerian time
derivative without any prior joint differentiability assumption.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open BoltzmannBlowup.Regular (phase_line_at slab_mem_nhds)

namespace BoltzmannBlowup.Fluid.Regular

/-- Characteristic equation for a physical phase-space field. -/
def Characteristic (ε S : ℝ) (F : Material) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ y v, HasDerivWithinAt (fun s => F s (freeX ε s y v,v))
    ((ε^2)⁻¹ * signed F t (freeX ε t y v,v)) (Icc 0 S) t

/-- A displacement of the starting time gives a spatial derivative
in this direction. -/
def reverseDirection (ε : ℝ) (v : Vel) : Phase := ((-ε⁻¹) • v,0)

/-- Observation after a forward flight by s from the point reached by
going back a time r. -/
def flight (ε : ℝ) (z : Phase) (s r : ℝ) : Phase :=
  (freeX ε s (freeX ε (-r) z.1 z.2) z.2,z.2)

/-- The diagonal of the two-time map fixes the observed phase point. -/
theorem flight_self (ε : ℝ) (z : Phase) (s : ℝ) : flight ε z s s = z := by
  have h := freeX_undo ε (-s) z.1 z.2
  rw [neg_neg] at h
  rw [flight,h]

/-- Varying the second time alone is an ordinary phase line. -/
theorem flight_line (ε : ℝ) (z : Phase) (s r : ℝ) :
    flight ε z s r = (freeX ε s z.1 z.2,z.2) + r • reverseDirection ε z.2 := by
  ext1
  · change freeX ε s (freeX ε (-r) z.1 z.2) z.2 =
      freeX ε s z.1 z.2 + r • ((-ε⁻¹) • z.2)
    simp only [freeX,div_eq_mul_inv]
    module
  · change z.2 = z.2 + r • (0:Vel)
    rw [smul_zero,add_zero]

variable {ε S : ℝ} {F : Material}

private theorem partial_forward (h : Characteristic ε S F) (z : Phase) {s : ℝ}
    (hs : s ∈ Ioo 0 S) (r : ℝ) :
    HasDerivAt (fun u => F u (flight ε z u r))
      ((ε^2)⁻¹ * signed F s (flight ε z s r)) s :=
  (h s (Ioo_subset_Icc_self hs) (freeX ε (-r) z.1 z.2) z.2).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)

private theorem partial_reverse (hj : PhysicalJets S F) (ε : ℝ) (z : Phase)
    {s : ℝ} (hs : s ∈ Ioo 0 S) (r : ℝ) :
    HasDerivAt (fun u => F s (flight ε z s u))
      (phaseJet F [reverseDirection ε z.2] s (flight ε z s r)) r := by
  simp only [flight_line]
  exact phase_line_at (hj.deriv [] _ s (Ioo_subset_Icc_self hs) _)

/-- The exact time derivative at a fixed phase point in the interior of
the time interval. -/
theorem Characteristic.time (h : Characteristic ε S F) (hj : PhysicalJets S F)
    {t : ℝ} (ht : t ∈ Ioo 0 S) (z : Phase) :
    HasDerivAt (fun s => F s z)
      ((ε^2)⁻¹ * signed F t z + phaseJet F [reverseDirection ε z.2] t z) t := by
  let A := fun s y => (ε^2)⁻¹ * signed F s y
  let B := phaseJet F [reverseDirection ε z.2]
  let X := fun p : ℝ × ℝ => (p.1,flight ε z p.1 p.2)
  have hx : Continuous X := by unfold X flight freeX; fun_prop
  have hc {U : Material} (hu : FlowFamily F U) :
      ContinuousAt (fun p : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ
        (U p.1 (flight ε z p.1 p.2))) (t,t) := by
    exact (hj.linear.continuousOn_scalar hu).continuousAt
      (slab_mem_nhds ht (flight ε z t t)) |>.comp (x := (t,t)) (f := X) hx.continuousAt
  have hA : FlowFamily F A := (family_self F).signed.scale _
  have hB : FlowFamily F B := .base _
  have hI : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,t), p.1 ∈ Ioo 0 S :=
    (continuous_fst.tendsto (t,t)).eventually (isOpen_Ioo.mem_nhds ht)
  have hd := hasStrictFDerivAt_uncurry_coprod
    (u := (t,t)) (f := fun s r => F s (flight ε z s r))
    (f₁ := fun s r => ContinuousLinearMap.toSpanSingleton ℝ (A s (flight ε z s r)))
    (f₂ := fun s r => ContinuousLinearMap.toSpanSingleton ℝ (B s (flight ε z s r)))
    (hI.mono fun p hp => (partial_forward h z hp p.2).hasFDerivAt)
    (hI.mono fun p hp => (partial_reverse hj ε z hp p.2).hasFDerivAt) (hc hA) (hc hB)
  have he := hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,s)) t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_id' t))
  change HasDerivAt (fun s => F s (flight ε z s s))
    ((1:ℝ) • A t (flight ε z t t) + (1:ℝ) • B t (flight ε z t t)) t at he
  simp only [one_smul,flight_self] at he
  exact he

end BoltzmannBlowup.Fluid.Regular
