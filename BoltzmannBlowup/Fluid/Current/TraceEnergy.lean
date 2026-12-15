module

public import BoltzmannBlowup.Fluid.Current.TracePath

/-!
# Everywhere energy and momentum identities

In Remark 4 of `sec:conclude`, weak continuity controls the energy
at a single time by the tangent plane to the kinetic energy at that
slice. The integrated dissipation and momentum flux are continuous,
so the full inequality and equations hold at every time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy.Trace.Path

open Averaging LerayAveraging LerayFlight
open Pressure (D)

variable {u w : Field} {G : MatrixField} {a : Vel → Vel}

/-- The primitive of the squared gradient is continuous on the closed half-line. -/
theorem dissipation (h : WeakFlow u G a) :
    ContinuousOn (fun t => ∫ z, matrixSq G z ∂slab t) (Ici 0) := by
  apply primitive
  intro U _
  rw [slab_eq_future]
  exact (Korn.matrix_integral h.gradient.mem).1.restrict

/-- The energy inequality from time zero holds even at exceptional times. -/
theorem energy (p : Path u w) (h : WeakFlow u G a) (t : ℝ) (ht : 0 ≤ t) :
    MemLp (w t) 2 volume ∧
    (1/2:ℝ) * (∫ x, ‖w t x‖^2) + 2 * (∫ z, matrixSq G z ∂slab t) ≤
      (1/2:ℝ) * (∫ x, ‖a x‖^2) := by
  let y := classOf (w t)
  let c := (1/2:ℝ) * ∫ x, ‖a x‖^2
  let P (s : ℝ) := ⟪classOf (w s),y⟫ - (1/2:ℝ) * ‖y‖^2 +
    2 * (∫ z, matrixSq G z ∂slab s)
  have hp : ContinuousOn P (Ici 0) :=
    ((p.weak y).sub continuousOn_const).add (continuousOn_const.mul (dissipation h))
  have he : ∀ᵐ s ∂volume.restrict (Ici 0), P s ≤ c := by
    filter_upwards [p.slice,h.energy] with s hs he
    have hsq := sq_nonneg ‖classOf (u s) - y‖
    rw [norm_sub_sq_real,class_norm he.1] at hsq
    unfold P c
    rw [class_congr he.1 hs]
    linarith only [hsq,he.2]
  have hp' := promote hp continuousOn_const he t ht
  unfold P c y at hp'
  rw [real_inner_self_eq_norm_sq,class_norm (p.mem t ht)] at hp'
  exact ⟨p.mem t ht,by linarith only [hp']⟩

/-- Divergence vanishes on each chosen time slice. -/
theorem divergence_zero (p : Path u w) (h : WeakFlow u G a)
    (φ : Potential) (hφ : Korn.Kernel φ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ i, ∫ x, w t x i * D i φ x) = 0 := by
  let y := classOf (pack (fun i => D i φ))
  rw [← inner_pack (p.mem t ht) hφ.derivative]
  refine unique (p.weak y) (continuousOn_const (c := 0)) ?_ ht
  filter_upwards [p.slice,h.energy,h.incompressible φ hφ] with s hs he hh
  rw [class_congr he.1 hs,inner_pack he.1 hφ.derivative]
  exact hh

/-- Integrated solenoidal momentum with the exact endpoint values. -/
theorem momentum (p : Path u w) (h : WeakFlow u G a)
    (W : Probe) (hW : ∀ i, Korn.Kernel (W i)) (hD : ∀ x, (∑ i, D i (W i) x) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ j, ∫ x, w t x j * W j x) - (∑ j, ∫ x, a x j * W j x) = balance w G W t := by
  let c := ∑ j, ∫ x, a x j * W j x
  rw [← inner_pack (p.mem t ht) hW,p.balance_eq h]
  refine unique ((p.weak (classOf (pack W))).sub (continuousOn_const (c := c)))
    (continuous_balance h hW) ?_ ht
  filter_upwards [p.slice,h.energy,h.momentum W hW hD] with s hs he hh
  rw [Pi.sub_apply,class_congr he.1 hs,inner_pack he.1 hW]
  exact hh

/-- The path satisfies all weak equations as a space-time field. -/
theorem flow (p : Path u w) (h : WeakFlow u G a) : WeakFlow w G a where
  initial := h.initial
  meas := p.meas
  mem U hU := (h.mem _ hU).ae_eq (p.slab_eq h U).symm
  gradient := p.gradient h
  incompressible φ hφ :=
    (ae_restrict_mem measurableSet_Ici).mono fun t ht => p.divergence_zero h φ hφ t ht
  momentum W hW hD :=
    (ae_restrict_mem measurableSet_Ici).mono fun t ht => p.momentum h W hW hD t ht
  energy := (ae_restrict_mem measurableSet_Ici).mono (p.energy h)

end BoltzmannBlowup.Fluid.LerayEntropy.Trace.Path
