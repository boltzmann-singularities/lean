module

public import BoltzmannBlowup.Comparison.Data
public import BoltzmannBlowup.Mild.Continuity
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Classical Boltzmann equation up to the initial time

In Theorem 1 (`theo:main`), equation (1.1), `eq:boltzmann`, holds on
every free line before focus. `IsMildFixedPoint.equation_before` uses
the fundamental theorem of calculus on the closed continuation interval
to include the right derivative at zero. The chain rule separates the
time and spatial derivatives in `IsMildFixedPoint.pdeWithin` and
`IsMildFixedPoint.pde`. Only the time derivative is one-sided at zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup

variable {k : Kernel} {d t : ℝ} {f : Gas}

/-- Away from the focusing time (1.1) holds on every characteristic,
with one-sided derivatives at the endpoints of the continuation interval. -/
theorem IsMildFixedPoint.derivWithin_line {L : ℝ} (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (ht : t ∈ Icc (0 : ℝ) L) (hne : t ≠ 1)
    (y v : Vel) :
    HasDerivWithinAt (fun s => f s (y + s • v) v)
      (collisionRhs k f t (y + t • v) v) (Icc 0 L) t := by
  let H := fun u : ℝ => collisionRhs k f u (y + u • v) v
  have hi : IntegrableOn H (Icc (0 : ℝ) L) :=
    (hf.gain_integrable_on L y v).sub (hf.loss_integrable_on L y v)
  have hcont : ContinuousWithinAt H (Icc 0 L) t := by
    have hc : ContinuousTo L f := (show ContinuousOn _ _ from hf.continuousOn_global hd hs).mono
      (fun _ hz => ⟨hz.1,mem_univ _⟩)
    have hT : Tendsto (fun u => u) (𝓝[Icc 0 L] t) (𝓝 t) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hI : ∀ᶠ u in 𝓝[Icc 0 L] t, u ∈ Icc (0 : ℝ) L := eventually_mem_nhdsWithin
    have hX : Tendsto (fun u : ℝ => y + u • v) (𝓝[Icc 0 L] t) (𝓝 (y + t • v)) :=
      ((show Continuous (fun u : ℝ => y + u • v) by fun_prop).tendsto t).mono_left
        nhdsWithin_le_nhds
    have hV : Tendsto (fun _ : ℝ => v) (𝓝[Icc 0 L] t) (𝓝 v) := tendsto_const_nhds
    exact (hf.1.gain_tendsto hc ht hne hT hI hX hV).sub
      ((hc.tendsto ht hT hI hX hV).mul (hf.1.loss_tendsto hc ht hne hT hI hX hV))
  have hmeas : StronglyMeasurableAtFilter H (𝓝[Icc 0 L] t) volume :=
    ⟨_, self_mem_nhdsWithin, hi.aestronglyMeasurable⟩
  have hInt : IntervalIntegrable H volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl ht.2))
  let : Fact (t ∈ Icc (0 : ℝ) L) := ⟨ht⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right hInt (s := Icc 0 L) hmeas hcont
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) L) :
      f u (y + u • v) v = datum k d y v + ∫ r in (0 : ℝ)..u, H r := by
    rw [hf.equation_initial_global hu.1, intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]
    rfl
  exact (h.const_add (datum k d y v)).congr he (he t ht)

/-- The material derivative in (1.1) on the entire pre-focus interval,
including the initial datum at time zero. -/
theorem IsMildFixedPoint.equation_before (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (ht : t ∈ Ico (0 : ℝ) 1) (y v : Vel) :
    HasDerivWithinAt (fun s => f s (y + s • v) v)
      (collisionRhs k f t (y + t • v) v) (Ico 0 1) t := by
  have hsub : Ico (0 : ℝ) 1 ⊆ Icc 0 2 :=
    Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num))
  exact (hf.derivWithin_line hd hs (hsub ht) ht.2.ne y v).mono hsub

private theorem transport_chain {y v : Vel} {D : ℝ × Vel × Vel →L[ℝ] ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1)
    (h : HasFDerivWithinAt (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) D
      (Ico 0 1 ×ˢ univ) (t, y + t • v, v)) :
    derivWithin (fun s => f s (y + t • v) v) (Ico 0 1) t +
      ⟪v, gradient (fun p => f t p v) (y + t • v)⟫ =
        derivWithin (fun s => f s (y + s • v) v) (Ico 0 1) t := by
  let x := y + t • v
  have hu := uniqueDiffOn_Ico 0 1 t ht
  have htime : derivWithin (fun s => f s x v) (Ico 0 1) t = D (1, 0, 0) := by
    have hp := HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (x, v))
    have hmap : MapsTo (fun s : ℝ => (s, x, v)) (Ico 0 1) (Ico 0 1 ×ˢ univ) :=
      fun _ hs => ⟨hs, mem_univ _⟩
    exact (h.comp_hasDerivWithinAt t (f := fun s => (s, x, v)) hp.hasDerivWithinAt
      hmap).derivWithin hu
  have hspace : fderiv ℝ (fun p => f t p v) x v = D (0, v, 0) := by
    have hp := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
    have hmap : ∀ᶠ p in 𝓝 x, (t, p, v) ∈ Ico (0 : ℝ) 1 ×ˢ univ :=
      Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩
    have h' := h.comp_hasFDerivAt x (f := fun p => (t, p, v)) hp hmap
    exact congrArg (fun L : Vel →L[ℝ] ℝ => L v) h'.fderiv
  have hline : derivWithin (fun s => f s (y + s • v) v) (Ico 0 1) t = D (1, v, 0) := by
    have hv : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
    have hp := HasDerivAt.prodMk (hasDerivAt_id' t) (HasDerivAt.prodMk hv (hasDerivAt_const t v))
    have hmap : MapsTo (fun s : ℝ => (s, y + s • v, v)) (Ico 0 1) (Ico 0 1 ×ˢ univ) :=
      fun _ hs => ⟨hs, mem_univ _⟩
    exact (h.comp_hasDerivWithinAt t (f := fun s => (s, y + s • v, v)) hp.hasDerivWithinAt
      hmap).derivWithin hu
  rw [real_inner_comm, inner_gradient_left, htime, hspace, hline, ← map_add]
  simp

/-- Equation (1.1) in gradient form, including the right time derivative at t = 0. -/
theorem IsMildFixedPoint.pdeWithin (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hsmooth : ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Ico 0 1 ×ˢ univ))
    (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    derivWithin (fun s => f s x v) (Ico 0 1) t + ⟪v, gradient (fun p => f t p v) x⟫ =
      gain k f f t x v - f t x v * loss k f t x v := by
  let y := x - t • v
  have h := (hsmooth.differentiableOn (by simp) (t, y + t • v, v)
    ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have he := (transport_chain ht h).trans
    ((hf.equation_before hd hs ht y v).derivWithin (uniqueDiffOn_Ico 0 1 t ht))
  simpa only [y, sub_add_cancel, collisionRhs] using he

/-- The classical Boltzmann equation (1.1) at every interior point before focus. -/
theorem IsMildFixedPoint.pde (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hsmooth : ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Ico 0 1 ×ˢ univ))
    (ht : t ∈ Ioo (0 : ℝ) 1) (x v : Vel) :
    deriv (fun s => f s x v) t + ⟪v, gradient (fun p => f t p v) x⟫ =
      gain k f f t x v - f t x v * loss k f t x v := by
  rw [← derivWithin_of_mem_nhds (Ico_mem_nhds ht.1 ht.2)]
  exact hf.pdeWithin hd hs hsmooth ⟨ht.1.le, ht.2⟩ x v

end BoltzmannBlowup
