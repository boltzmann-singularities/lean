module

public import BoltzmannBlowup.Fluid.Current.Trace

/-!
# Reconstructing time slices by Riesz representation

In Remark 4 of `sec:conclude`, use separability only to compare
representatives almost everywhere. The trace itself is evaluated on
all spatial L² tests and all times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy.Trace

open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : ℝ → E} {C : ℝ}

/-- Equality of scalar tests outside test-dependent null sets implies almost sure
equality of two paths with values in a separable Hilbert space. -/
theorem ae_equal [SeparableSpace E] {v : ℝ → E}
    (he : ∀ x, ∀ᵐ t ∂volume.restrict (Ici 0), ⟪u t,x⟫ = ⟪v t,x⟫) :
    u =ᵐ[volume.restrict (Ici 0)] v := by
  filter_upwards [ae_all_iff.mpr (fun n => he (denseSeq E n))] with t ht
  exact ext_inner_right ℝ fun y => congrFun ((denseRange_denseSeq E).equalizer
    (g := fun x => ⟪u t,x⟫) (h := fun x => ⟪v t,x⟫)
    (by fun_prop) (by fun_prop) (funext ht)) y

private theorem linear_values (p : E → ℝ → ℝ) (hp : ∀ x, ContinuousOn (p x) (Ici 0))
    (he : ∀ x, ∀ᵐ t ∂volume.restrict (Ici 0), p x t = ⟪u t,x⟫)
    {t : ℝ} (ht : 0 ≤ t) : ∃ A : E →ₗ[ℝ] ℝ, ∀ x, A x = p x t := by
  suffices ha : ∀ x y, p (x+y) t = p x t + p y t by
    have hm (a : ℝ) (x : E) : p (a • x) t = a * p x t := by
      apply unique (hp _) ((continuousOn_const (c := a)).mul (hp x)) _ ht
      filter_upwards [he (a • x),he x] with s hs hs'
      simp only [Pi.mul_apply,hs,hs',real_inner_smul_right]
    exact ⟨{ toFun := fun x => p x t, map_add' := ha, map_smul' := hm },fun x => rfl⟩
  intro x y
  apply unique (hp _) ((hp x).add (hp y)) _ ht
  filter_upwards [he (x+y),he x,he y] with s hs hx hy
  simp only [Pi.add_apply,hs,hx,hy,inner_add_right]

private theorem trace_at [CompleteSpace E] (hu : ∀ᵐ t ∂volume.restrict (Ici 0), ‖u t‖ ≤ C)
    (p : E → ℝ → ℝ) (hp : ∀ x, ContinuousOn (p x) (Ici 0))
    (he : ∀ x, ∀ᵐ t ∂volume.restrict (Ici 0), p x t = ⟪u t,x⟫)
    {t : ℝ} (ht : 0 ≤ t) : ∃ v : E, ∀ x, ⟪v,x⟫ = p x t := by
  obtain ⟨A,hA⟩ := linear_values p hp he ht
  have hB (x : E) : ‖A x‖ ≤ C * ‖x‖ := by
    rw [hA]
    apply promote (hp x).norm (continuousOn_const (c := C * ‖x‖)) _ _ ht
    filter_upwards [hu,he x] with s hs he'
    rw [he']
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (A.mkContinuous C hB),fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hA x

/-- A bounded path admitting continuous scalar representatives for all tests admits
a weakly continuous realization. The values for negative times are extended by the trace
at zero. -/
theorem choose_path [CompleteSpace E] [SeparableSpace E]
    (hu : ∀ᵐ t ∂volume.restrict (Ici 0), ‖u t‖ ≤ C) (ht : tests u = ⊤) :
    ∃ v : ℝ → E, v =ᵐ[volume.restrict (Ici 0)] u ∧
      ∀ x, Continuous (fun t => ⟪v t,x⟫) := by
  have ha (x : E) : ∃ p : ℝ → ℝ, ContinuousOn p (Ici 0) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0), p t = ⟪u t,x⟫ :=
    show x ∈ tests u by rw [ht]; trivial
  choose p hp he using ha
  choose v hv using fun t => trace_at hu p hp he (le_max_left (0:ℝ) t)
  refine ⟨v,ae_equal fun x => ?_,fun x => ?_⟩
  · filter_upwards [he x,ae_restrict_mem measurableSet_Ici] with t hs ht
    rw [hv,max_eq_right ht,hs]
  · simp_rw [hv]
    exact (hp x).comp_continuous (by fun_prop) (fun t => le_max_left _ _)

end BoltzmannBlowup.Fluid.LerayEntropy.Trace
