module

public import BoltzmannBlowup.Regularity.PartialPhase
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time integration of the differentiated characteristic equation

In `sec:regular` we differentiate the integral equation for the
regular gas in a fixed phase direction. Joint continuity bounds the
derivative on the product of a compact time interval and a compact
line segment, justifying the exchange in `integral_phase_swap`.
The fundamental theorem gives the interior time derivative in
`integral_time_deriv`. The same exchange applies to spatial derivatives
in free transport coordinates for the energy estimate.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology

namespace BoltzmannBlowup.Regular

variable {T : ℝ} {F G U V : Field} {h : Phase}

private theorem time_continuousOn
    (hc : ContinuousOn (fun p : ℝ × Phase => U p.1 p.2) (Icc 0 T ×ˢ univ))
    (z : Phase) :
    ContinuousOn (fun t => U t z) (Icc (0 : ℝ) T) :=
  hc.comp (f := fun t => (t,z)) (by fun_prop) (fun _ ht => ⟨ht,mem_univ _⟩)

/-- Differentiate a time integral along a fixed phase direction, using
continuity of the directional derivative on the whole slab. -/
theorem integral_phase_swap (hT : 0 < T)
    (hc : ContinuousOn (fun p : ℝ × Phase => U p.1 p.2) (Icc 0 T ×ˢ univ))
    (hd : ContinuousOn (fun p : ℝ × Phase => V p.1 p.2) (Icc 0 T ×ˢ univ))
    (he : ∀ t ∈ Icc 0 T, ∀ z, F t z = F 0 z + ∫ u in Icc 0 t, U u z)
    (hf : ∀ t ∈ Icc 0 T, ∀ z, HasLineDerivAt ℝ (F t) (G t z) z h)
    (hu : ∀ t ∈ Icc 0 T, ∀ z, HasLineDerivAt ℝ (U t) (V t z) z h) :
    ∀ t ∈ Icc 0 T, ∀ z, G t z = G 0 z + ∫ u in Icc 0 t, V u z := by
  intro t ht z
  let A := fun (x u : ℝ) => U u (z + x • h)
  let B := fun (x u : ℝ) => V u (z + x • h)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hi (x : ℝ) : IntegrableOn (A x) (Icc 0 t) :=
    ((time_continuousOn hc (z + x • h)).mono hsub).integrableOn_Icc
  have hj (x : ℝ) : IntegrableOn (B x) (Icc 0 t) :=
    ((time_continuousOn hd (z + x • h)).mono hsub).integrableOn_Icc
  have hb : ContinuousOn (fun p : ℝ × ℝ => B p.2 p.1) (Icc 0 t ×ˢ Icc (-1) 1) :=
    hd.comp (f := fun p : ℝ × ℝ => (p.1,z + p.2 • h)) (by fun_prop)
      (fun _ hp => ⟨hsub hp.1,mem_univ _⟩)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hb
  have hB : ∀ᵐ u ∂volume.restrict (Icc 0 t), ∀ x ∈ Icc (-1 : ℝ) 1, ‖B x u‖ ≤ C :=
    (ae_restrict_mem measurableSet_Icc).mono fun u hu x hx => hC (u,x) ⟨hu,hx⟩
  have hder : ∀ᵐ u ∂volume.restrict (Icc 0 t), ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun r => A r u) (B x u) x :=
    (ae_restrict_mem measurableSet_Icc).mono fun u hmem x _ =>
      phase_line_at (hu u (hsub hmem) (z + x • h))
  have hi' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A) (F' := B) (bound := fun _ => C) (x₀ := 0)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun x => (hi x).aestronglyMeasurable) (hi 0)
    (hj 0).aestronglyMeasurable hB (integrableOn_const measure_Icc_lt_top.ne) hder).2
  have h₀ : HasDerivAt (fun x : ℝ => F 0 (z + x • h)) (G 0 z) 0 := hf 0 ⟨le_rfl,hT.le⟩ z
  have ht' : HasDerivAt (fun x : ℝ => F t (z + x • h)) (G t z) 0 := hf t ht z
  have hd' := h₀.add hi'
  simp only [A,B,zero_smul,add_zero] at hd'
  exact ht'.unique (hd'.congr_of_eventuallyEq (Eventually.of_forall fun x => he t ht _))

/-- Differentiate the characteristic equation in time at an interior point. -/
theorem integral_time_deriv
    (hc : ContinuousOn (fun p : ℝ × Phase => U p.1 p.2) (Icc 0 T ×ˢ univ))
    (he : ∀ t ∈ Icc 0 T, ∀ z, F t z = F 0 z + ∫ u in Icc 0 t, U u z) :
    ∀ t ∈ Ioo 0 T, ∀ z, HasDerivAt (fun s => F s z) (U t z) t := by
  intro t ht z
  have huv := time_continuousOn hc z
  have hi : IntervalIntegrable (fun s => U s z) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
      ((huv.mono (Icc_subset_Icc le_rfl ht.2.le)).integrableOn_Icc)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((huv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (huv.continuousAt (Icc_mem_nhds ht.1 ht.2))
  refine (hd.const_add (F 0 z)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [he s hs, intervalIntegral.integral_of_le hs.1, integral_Icc_eq_integral_Ioc]

end BoltzmannBlowup.Regular
