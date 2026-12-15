module

public import BoltzmannBlowup.Fluid.Current.Trajectory

/-!
# Weak time traces in a real Hilbert space

For Remark 4 of `sec:conclude`, the equations first give continuity
only against a small set of spatial tests, and only after an exceptional
set of times depending on the test is removed. Uniform energy makes the
subspace of such tests closed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy.Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : ℝ → E} {f g : ℝ → ℝ} {x y : E} {C : ℝ}

/-- Continuous scalar representatives on the positive time axis are unique. -/
theorem unique (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h : f =ᵐ[volume.restrict (Ici 0)] g) : EqOn f g (Ici 0) :=
  Measure.eqOn_of_ae_eq h hf hg (by rw [interior_Ici, closure_Ioi])

/-- A bound between continuous functions passes to all nonnegative times. -/
theorem promote (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h : ∀ᵐ t ∂volume.restrict (Ici 0), f t ≤ g t) :
    ∀ t ≥ 0, f t ≤ g t := by
  have he : (fun t => max (f t) (g t)) =ᵐ[volume.restrict (Ici 0)] g :=
    h.mono fun _ ht => max_eq_right ht
  intro t ht
  exact max_eq_right_iff.mp (unique (continuous_max.comp_continuousOn (hf.prodMk hg)) hg he ht)

/-- The subspace of tests admitting continuous representatives of the pairing. -/
def tests (u : ℝ → E) : Submodule ℝ E where
  carrier := {x | ∃ p : ℝ → ℝ, ContinuousOn p (Ici 0) ∧
    ∀ᵐ t ∂volume.restrict (Ici 0), p t = ⟪u t, x⟫}
  zero_mem' := ⟨fun _ => 0, continuousOn_const, ae_of_all _ fun _ => by simp⟩
  add_mem' := by
    rintro x y ⟨p,hp,he⟩ ⟨q,hq,hf⟩
    refine ⟨_,hp.add hq,?_⟩
    filter_upwards [he,hf] with t ht hu
    simp only [Pi.add_apply,ht,hu,inner_add_right]
  smul_mem' := by
    rintro a x ⟨p,hp,he⟩
    refine ⟨_,(continuousOn_const (c := a)).mul hp,?_⟩
    filter_upwards [he] with t ht
    simp only [Pi.mul_apply,ht,real_inner_smul_right]

private theorem dist_bound (hu : ∀ᵐ t ∂volume.restrict (Ici 0), ‖u t‖ ≤ C)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hx : ∀ᵐ t ∂volume.restrict (Ici 0), f t = ⟪u t,x⟫)
    (hy : ∀ᵐ t ∂volume.restrict (Ici 0), g t = ⟪u t,y⟫) :
    ∀ t ≥ 0, dist (f t) (g t) ≤ C * dist x y := by
  refine promote (f := fun t => dist (f t) (g t)) ?_ continuousOn_const ?_
  · simp only [dist_eq_norm]
    exact (hf.sub hg).norm
  filter_upwards [hu,hx,hy] with t ht he he'
  rw [he,he',dist_eq_norm,← inner_sub_right,dist_eq_norm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

/-- Uniform boundedness of the velocity implies norm closedness of the space of tests. -/
theorem tests_closed (hC : 0 ≤ C) (hu : ∀ᵐ t ∂volume.restrict (Ici 0), ‖u t‖ ≤ C) :
    IsClosed (↑(tests u) : Set E) := by
  refine IsSeqClosed.isClosed fun v x hv hx => ?_
  change ∀ n, ∃ p : ℝ → ℝ, ContinuousOn p (Ici 0) ∧
    ∀ᵐ t ∂volume.restrict (Ici 0), p t = ⟪u t,v n⟫ at hv
  choose p hp he using hv
  have hc : UniformCauchySeqOn p atTop (Ici (0:ℝ)) := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (ε / (C+1)) (by positivity)
    refine ⟨n,fun a ha b hb t ht => (dist_bound hu (hp a) (hp b) (he a) (he b) t ht).trans_lt ?_⟩
    have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp (hn a ha b hb)
    nlinarith only [hh,dist_nonneg (x := v a) (y := v b)]
  let q (t : ℝ) := limUnder atTop (fun n => p n t)
  have hq : TendstoUniformlyOn p q atTop (Ici (0:ℝ)) :=
    hc.tendstoUniformlyOn_of_tendsto fun _ ht =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq ht))
  refine ⟨q,hq.continuousOn (Eventually.frequently (.of_forall hp)),?_⟩
  filter_upwards [ae_all_iff.mpr he,ae_restrict_mem measurableSet_Ici] with t ht ht'
  exact tendsto_nhds_unique (hq.tendsto_at ht')
    ((tendsto_const_nhds.inner hx).congr' (.of_forall fun n => (ht n).symm))

end BoltzmannBlowup.Fluid.LerayEntropy.Trace
