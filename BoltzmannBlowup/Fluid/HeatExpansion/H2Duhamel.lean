module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Source
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duhamel's formula in transport coordinates

For §2 (`sec:regular`, `eq:approx`), `Solves` uses the time derivative in
free coordinates. `Mild` is the original-space integral equation with
continuous trajectories. `solves_iff_mild` identifies these two notions
including one-sided derivatives at the endpoints.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace BoltzmannBlowup.Fluid.H2.Dynamics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (D : Dynamics E)

/-- The pulled-back fluctuation in free coordinates. -/
def material (ε : ℝ) (u : ℝ → E) (t : ℝ) := D.shift (t/ε) (u t)

/-- Undo the free-coordinate transformation. -/
theorem undo (ε : ℝ) (u : ℝ → E) (t : ℝ) :
    D.shift (-(t/ε)) (D.material ε u t) = u t := by
  rw [material,D.shift_add,neg_add_cancel,D.shift_zero]

/-- The free-coordinate vector field pulled back to an actual trajectory. -/
theorem vector_material (ε : ℝ) (u : ℝ → E) (t : ℝ) :
    D.vector ε t (D.material ε u t) = D.shift (t/ε) (D.source ε (u t)) := by
  rw [vector,D.undo]

/-- Differential equation in free coordinates. -/
structure Solves (ε : ℝ) (u : ℝ → E) (I : Set ℝ) : Prop where
  /-- Material time derivative, including one-sided derivatives at endpoints. -/
  deriv : ∀ t ∈ I, HasDerivWithinAt (D.material ε u)
    (D.vector ε t (D.material ε u t)) I t

/-- Continuous mild solution in the original coordinates, with a Duhamel
formula on every closed subinterval. -/
structure Mild (ε : ℝ) (u : ℝ → E) (I : Set ℝ) : Prop where
  /-- Strong continuity of the fluctuation. -/
  continuous : ContinuousOn u I
  /-- Duhamel's equation. -/
  integral : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ I → u b =
    D.shift ((a-b)/ε) (u a) + ∫ t in a..b, D.shift ((t-b)/ε) (D.source ε (u t))

variable {D} {ε a b t : ℝ} {u : ℝ → E} {I J : Set ℝ}

/-- Restricting the differential equation to a smaller time set. -/
theorem Solves.mono (h : D.Solves ε u I) (hs : J ⊆ I) : D.Solves ε u J :=
  ⟨fun x hx => (h.deriv x (hs hx)).mono hs⟩

/-- Strong continuity along free transport. -/
theorem Solves.material_continuous (h : D.Solves ε u I) :
    ContinuousOn (D.material ε u) I := HasDerivWithinAt.continuousOn h.deriv

/-- Strong continuity of the original trajectory. -/
theorem Solves.continuous (h : D.Solves ε u I) : ContinuousOn u I := by
  have hc : ContinuousOn (fun t => D.shift (-(t/ε)) (D.material ε u t)) I :=
    D.shift_continuous.comp_continuousOn
      ((continuous_id.div_const ε).neg.continuousOn.prodMk h.material_continuous)
  exact hc.congr fun t _ => (D.undo ε u t).symm

/-- The source transported back into free coordinates is continuous. -/
theorem free_source_continuous (D : Dynamics E) (ε : ℝ) (hu : ContinuousOn u I) :
    ContinuousOn (fun t => D.shift (t/ε) (D.source ε (u t))) I :=
  D.shift_continuous.comp_continuousOn
    ((continuous_id.div_const ε).continuousOn.prodMk
      ((D.source_continuous ε).comp_continuousOn hu))

variable [CompleteSpace E]

/-- Integrate the material derivative on any closed subinterval. -/
theorem Solves.integrated (h : D.Solves ε u I) (hab : a ≤ b) (hs : Icc a b ⊆ I) :
    (∫ t in a..b, D.shift (t/ε) (D.source ε (u t))) =
      D.material ε u b - D.material ε u a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (h.material_continuous.mono hs) ?_
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((D.free_source_continuous ε h.continuous).mono hs).integrableOn_Icc)
  intro t ht
  have hd := (h.mono hs).deriv t (Ioo_subset_Icc_self ht)
  rw [D.vector_material] at hd
  exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Return to the original coordinates to obtain Duhamel's formula. -/
theorem Solves.mild (h : D.Solves ε u I) : D.Mild ε u I := by
  refine ⟨h.continuous,fun a b hab hs => ?_⟩
  have he := congrArg (D.shift (-(b/ε))) (h.integrated hab hs)
  rw [map_sub,D.undo,material,D.shift_add,← LinearIsometry.intervalIntegral_comp_comm] at he
  have hs' (t : ℝ) : -(b/ε) + t/ε = (t-b)/ε := by rw [sub_div]; abel
  simp_rw [D.shift_add,hs'] at he
  exact sub_eq_iff_eq_add'.mp he.symm

private theorem primitive {w : ℝ → E} (hc : ContinuousOn w (Icc a b))
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u => ∫ s in a..u, w s) (w t) (Icc a b) t := by
  let g := fun s => w (max a (min b s))
  have hgc : Continuous g := hc.comp_continuous
    (f := fun s => max a (min b s)) (by fun_prop)
    (fun s => ⟨le_max_left ..,max_le (ht.1.trans ht.2) (min_le_left ..)⟩)
  have he (s : ℝ) (hs : s ∈ Icc a b) : g s = w s := by
    unfold g
    rw [min_eq_right hs.2,max_eq_right hs.1]
  have hd := (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a t)
    (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).hasDerivWithinAt (s := Icc a b)
  rw [he t ht] at hd
  refine hd.congr_of_mem (fun r hr => ?_) ht
  rw [intervalIntegral.integral_of_le hr.1,intervalIntegral.integral_of_le hr.1]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (he s ⟨hs.1.le,hs.2.trans hr.2⟩).symm

/-- The integral equation determines the time derivative in free coordinates
even at the two endpoints. -/
theorem Mild.solves (h : D.Mild ε u (Icc a b)) : D.Solves ε u (Icc a b) := by
  refine ⟨fun t ht => ?_⟩
  rw [D.vector_material]
  refine ((primitive (D.free_source_continuous ε h.continuous) ht).const_add
    (D.material ε u a)).congr_of_mem (fun r hr => ?_) ht
  have he := congrArg (D.shift (r/ε)) (h.integral a r hr.1 (Icc_subset_Icc le_rfl hr.2))
  rw [map_add,← LinearIsometry.intervalIntegral_comp_comm] at he
  have hs (s : ℝ) : r/ε + (s-r)/ε = s/ε := by rw [sub_div]; abel
  simp_rw [D.shift_add,hs] at he
  exact he

/-- Differential and integral formulations agree on every closed interval. -/
theorem solves_iff_mild :
    D.Solves ε u (Icc a b) ↔ D.Mild ε u (Icc a b) :=
  ⟨Solves.mild,Mild.solves⟩

end BoltzmannBlowup.Fluid.H2.Dynamics
