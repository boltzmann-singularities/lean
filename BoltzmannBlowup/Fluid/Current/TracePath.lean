module

public import BoltzmannBlowup.Fluid.Current.TraceClassical

/-!
# A space-time field with weakly continuous slices

For the representative in Remark 4 of `sec:conclude`, choose the
classical field before the terminal time and a Borel realization of
the weak trace thereafter. Pairings in the entire momentum equation
are preserved by this replacement.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy.Trace

open Averaging LerayAveraging LerayFlight
open Pressure (D)

variable {u w f : Field} {G : MatrixField} {T : ℝ} {a : Vel → Vel}

/-- A jointly measurable representative with the same values almost everywhere and a
weakly continuous spatial L² class. -/
structure Path (u w : Field) : Prop where
  /-- A single exceptional set for the spatial equality. -/
  slice : ∀ᵐ t ∂volume.restrict (Ici 0), w t =ᵐ[volume] u t
  /-- Joint measurability. -/
  meas : Measurable (Function.uncurry w)
  /-- Finite energy of each chosen slice. -/
  mem : ∀ t ≥ 0, MemLp (w t) 2 volume
  /-- Weak time continuity. -/
  weak : ∀ y, ContinuousOn (fun t => ⟪classOf (w t),y⟫) (Ici 0)

/-- Choose the representative by splicing the two fields at the terminal time. -/
theorem path (h : WeakFlow u G (f 0)) (hf : NS T f)
    (ha : ∀ᵐ t ∂volume.restrict (Ico 0 T), u t =ᵐ[volume] f t) :
    ∃ w, Path u w ∧ EqOn w f (Ico 0 T) := by
  obtain ⟨v,he,hv⟩ := realization h
  obtain ⟨g,hg,he'⟩ := measurable_realization hv
  let w : Field := fun t => if t ∈ Ico 0 T then f t else g t
  have hw (t) : w t =ᵐ[volume] ⇑(v t) := by
    by_cases ht : t ∈ Ico 0 T
    · rw [show w t = f t from ite_eq_left ht,classical_eq hf ha he hv ht]
      exact (class_eq (classical_mem hf ht)).symm
    rw [show w t = g t from ite_eq_right ht]
    exact he' t
  refine ⟨w,⟨?_,?_,fun t _ => (Lp.memLp (v t)).ae_eq (hw t).symm,?_⟩,
    fun t ht => ite_eq_left ht⟩
  · filter_upwards [he,h.energy] with t ht ht'
    refine (hw t).trans ?_
    rw [ht]
    exact class_eq ht'.1
  · classical
    let A : Set ST := Ico 0 T ×ˢ univ
    have hm : MeasurableSet A := measurableSet_Ico.prod MeasurableSet.univ
    have hf' : Measurable (A.piecewise (Function.uncurry f) 0) :=
      (classical_on hf).measurable_piecewise continuousOn_const hm
    have hww : Function.uncurry w =
        A.piecewise (A.piecewise (Function.uncurry f) 0) (Function.uncurry g) := by
      funext z
      by_cases hz : z.1 ∈ Ico 0 T <;> simp [A,hz,w,Function.uncurry,-mem_Ico]
    rw [hww]
    exact hf'.piecewise hm hg
  · intro y
    refine (hv y).continuousOn.congr fun t _ => ?_
    rw [class_congr (Lp.memLp (v t)) (hw t),class_self]

/-- Equality for space-time integrals over every slab. -/
theorem Path.slab_eq (p : Path u w) (h : WeakFlow u G a) (t : ℝ) :
    Function.uncurry w =ᵐ[slab t] Function.uncurry u := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun p.meas h.meas)).mpr
  exact ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self p.slice

/-- The same gradient represents the spatial derivatives of the chosen path. -/
theorem Path.gradient (p : Path u w) (h : WeakFlow u G a) :
    WeakGradient w G := by
  refine ⟨h.gradient.meas,h.gradient.mem,?_⟩
  intro i j U hU φ hφ hc
  rw [h.gradient.weak i j U hU φ hφ hc]
  congr 1
  apply integral_congr_ae
  filter_upwards [p.slab_eq h U] with z hz
  change w z.1 z.2 = u z.1 z.2 at hz
  simp only [fieldComponent,hz]

/-- The nonlinear and viscous terms in the momentum balance are unchanged. -/
theorem Path.balance_eq (p : Path u w) (h : WeakFlow u G a) (W : Probe) (t : ℝ) :
    balance w G W t = balance u G W t := by
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [p.slab_eq h t] with z hz
  change w z.1 z.2 = u z.1 z.2 at hz
  rw [hz]

/-- Temporal weak continuity expressed using actual field values. -/
theorem Path.continuous (p : Path u w) {b : Vel → Vel} (hb : MemLp b 2 volume) :
    ContinuousOn (fun t => ∫ x, ⟪w t x,b x⟫) (Ici 0) :=
  (p.weak (classOf b)).congr fun t ht => (inner_class (p.mem t ht) hb).symm

end BoltzmannBlowup.Fluid.LerayEntropy.Trace
