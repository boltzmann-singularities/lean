module

public import BoltzmannBlowup.Fluid.Current.TraceSpace

/-!
# Integrated momentum and continuous time tests

For Remark 4 of `sec:conclude`, local time integrability of each
term in the momentum equation gives continuity of the primitive.
The test space of the weak flow is consequently all of spatial L².
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy.Trace

open Averaging LerayAveraging LerayFlight
open Pressure (D)

variable {u : Field} {f : Vel → Vel} {G : MatrixField} {W : Probe} {t : ℝ}

/-- A space-time integral up to a moving endpoint is continuous. -/
theorem primitive {a : ST → ℝ} (ha : ∀ U ≥ 0, Integrable a (slab U)) :
    ContinuousOn (fun t => ∫ z, a z ∂slab t) (Ici 0) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hc : ContinuousOn (fun t => ∫ z, a z ∂slab t) (Icc 0 (t+1)) := by
    refine (intervalIntegral.continuousOn_primitive_Icc
      (show IntegrableOn (fun s => ∫ x, a (s,x)) (Icc 0 (t+1)) volume from
        (ha (t+1) (by positivity)).integral_prod_left)).congr ?_
    exact fun s hs => integral_prod _ (ha s hs.1)
  apply (hc t ⟨ht,by linarith⟩).mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))

/-- Convective flux and viscous stress paired with the spatial gradient of the test. -/
def balance (u : Field) (G : MatrixField) (W : Probe) (t : ℝ) :=
  ∑ j, ∑ i, ∫ z, (u z.1 z.2 j * u z.1 z.2 i - 2 * G i j z) *
    D i (W j) z.2 ∂slab t

/-- Time continuity of the integrated momentum flux. -/
theorem continuous_balance (h : WeakFlow u G f) (hW : ∀ i, Korn.Kernel (W i)) :
    ContinuousOn (balance u G W) (Ici 0) := by
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun i _ => ?_
  refine primitive fun U hU => ?_
  have hu (l) : MemLp (fieldComponent u l) 2 (slab U) :=
    memLp_piLp_iff.mp (h.mem _ hU) l
  have hg : MemLp (G i j) 2 (slab U) := by
    rw [slab_eq_future]
    exact (h.gradient.mem i j).restrict _
  have hd := (hW j).derivative i
  obtain ⟨B,hB⟩ := hd.compact.exists_bound_of_continuous hd.smooth.continuous
  have hv : MemLp (fun z : ST => D i (W j) z.2) 2 (slab U) :=
    (show Good (D i (W j)) from ⟨hd.smooth,hd.compact⟩).sq.memLp.comp_snd _
  simp_rw [sub_mul,mul_assoc (2:ℝ)]
  exact (((hu j).integrable_mul (hu i)).mul_bdd hv.aestronglyMeasurable
    (.of_forall fun z => hB z.2)).sub ((hg.integrable_mul hv).const_mul 2)

/-- Essential uniform L² bound for the Hilbert path. -/
theorem energy_bound (h : WeakFlow u G f) :
    ∀ᵐ t ∂volume.restrict (Ici 0), ‖(classOf ∘ u) t‖ ≤ ‖classOf f‖ := by
  filter_upwards [h.energy] with t ht
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Function.comp_apply,class_norm ht.1,class_norm h.initial]
  have hn : 0 ≤ ∫ z, matrixSq G z ∂slab t := integral_nonneg (matrixSq_nonneg _)
  linarith only [ht.2,hn]

/-- Every spatial L² test admits a continuous scalar representative. -/
theorem all_tests (h : WeakFlow u G f) : tests (classOf ∘ u) = ⊤ := by
  apply total (tests_closed (norm_nonneg _) (energy_bound h))
  · intro W hW hd
    refine ⟨_,(continuous_balance h hW).add
      (continuousOn_const (c := ∑ j, ∫ x, f x j * W j x)),?_⟩
    filter_upwards [h.momentum W hW hd,h.energy] with t ht he
    rw [Function.comp_apply,inner_pack he.1 hW]
    exact (sub_eq_iff_eq_add.mp ht).symm
  · intro φ hφ
    refine ⟨fun _ => 0,continuousOn_const,?_⟩
    filter_upwards [h.incompressible φ hφ,h.energy] with t ht he
    rw [Function.comp_apply,inner_pack he.1 hφ.derivative]
    exact ht.symm

/-- Weakly continuous realization in the spatial Hilbert space. -/
theorem realization (h : WeakFlow u G f) :
    ∃ v : ℝ → H, v =ᵐ[volume.restrict (Ici 0)] (classOf ∘ u) ∧
      ∀ y, Continuous (fun t => ⟪v t,y⟫) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact choose_path (energy_bound h) (all_tests h)

end BoltzmannBlowup.Fluid.LerayEntropy.Trace
