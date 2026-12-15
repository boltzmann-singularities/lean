module

public import BoltzmannBlowup.Fluid.Pulse.Limits
public import BoltzmannBlowup.Fluid.Space.Algebra

/-!
# Passing the error estimate through the spatial limit

For the upper cutoff of `eq:free`, the current and gradient stabilise
locally. We retain finiteness and a common norm bound by Fatou's lemma.
The fixed factor four comes from applying it to each of the four
Lebesgue norms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

/-- A finite sum in X, with its triangle bound. -/
theorem xNorm_partial (f : ℕ → Vel → Vel) (hf : ∀ k, MemX (f k)) (J : ℕ) :
    MemX (∑ k ∈ Finset.range J, f k) ∧
    xNorm (∑ k ∈ Finset.range J, f k) ≤ ∑ k ∈ Finset.range J, xNorm (f k) := by
  induction J with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, xNorm_zero, le_refl, and_true]; exact memX_zero
  | succ J ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact ⟨ih.1.add (hf J),(xNorm_add_le ih.1 (hf J)).trans (add_le_add_left ih.2 _)⟩

/-- Each derivative norm occurring in X is bounded by the full norm. -/
theorem column_bound (f : Vel → Vel) (i : Fin 3) :
    (eLpNorm (spatialDerivative i f) 2 volume).toReal ≤ xNorm f := by
  refine le_trans ?_ (gradNorm_le_xNorm f)
  exact Finset.single_le_sum (f := fun j => (eLpNorm (spatialDerivative j f) 2 volume).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)

/-- Pointwise convergence of values and first derivatives to a smooth
field preserves a uniform bound up to the number of components in X. -/
theorem xNorm_closed {f : ℕ → Vel → Vel} {g : Vel → Vel} {C : ℝ}
    (hf : ∀ J, MemX (f J)) (hc : ContDiff ℝ ∞ g)
    (hg : ∀ x, Tendsto (fun J => f J x) atTop (𝓝 (g x)))
    (hd : ∀ x, Tendsto (fun J => fderiv ℝ (f J) x) atTop (𝓝 (fderiv ℝ g x)))
    (hb : ∀ᶠ J in atTop, xNorm (f J) ≤ C) :
    MemX g ∧ xNorm g ≤ 4*C := by
  have h₁ : MemLp g 6 volume ∧ (eLpNorm g 6 volume).toReal ≤ C := by
    refine lp_closed (f := f) (fun J => (hf J).2.1) hc.continuous.aestronglyMeasurable ?_ ?_
    · exact hg
    filter_upwards [hb] with J hJ
    exact (le_add_of_nonneg_right (gradNorm_nonneg _)).trans hJ
  have h₂ (i : Fin 3) : MemLp (spatialDerivative i g) 2 volume ∧
      (eLpNorm (spatialDerivative i g) 2 volume).toReal ≤ C := by
    have hc' : Continuous (spatialDerivative i g) :=
      (hc.continuous_fderiv (by simp)).clm_apply continuous_const
    refine lp_closed (f := fun J => spatialDerivative i (f J))
      (fun J => (hf J).2.2 i) hc'.aestronglyMeasurable ?_ ?_
    · intro x
      have he : Continuous (fun A : Vel →L[ℝ] Vel => A (axis i)) :=
        continuous_id.clm_apply continuous_const
      exact (he.tendsto _).comp (hd x)
    filter_upwards [hb] with J hJ
    exact (column_bound _ i).trans hJ
  refine ⟨⟨hc,h₁.1,fun i => (h₂ i).1⟩, ?_⟩
  refine (add_le_add h₁.2 (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h₂ i).2)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

/-- Closedness up to the fixed number of terms defining X. -/
theorem xNorm_limit {f : ℕ → Vel → Vel} {g : Vel → Vel} {C : ℝ}
    (hf : ∀ J, MemX (f J)) (hg : ∀ x, ∀ᶠ J in atTop, f J =ᶠ[𝓝 x] g)
    (hb : ∀ᶠ J in atTop, xNorm (f J) ≤ C) :
    MemX g ∧ xNorm g ≤ 4*C := by
  have hc : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨J,hJ⟩ := (hg x).exists
    exact (hf J).1.contDiffAt.congr_of_eventuallyEq hJ.symm
  refine xNorm_closed hf hc ?_ ?_ hb
  · intro x
    refine EventuallyEq.tendsto ?_
    filter_upwards [hg x] with J hJ using hJ.eq_of_nhds
  · intro x
    refine EventuallyEq.tendsto ?_
    filter_upwards [hg x] with J hJ using hJ.fderiv_eq

/-- A bound for the limit from the weighted scalar majorants of all terms. -/
theorem xNorm_series {f : ℕ → Vel → Vel} {g : Vel → Vel} {a : ℕ → ℝ} {w C : ℝ}
    (hw : 0 < w) (hf : ∀ k, MemX (f k) ∧ w * xNorm (f k) ≤ a k)
    (hg : ∀ x, ∀ᶠ J in atTop, (∑ k ∈ Finset.range J, f k) =ᶠ[𝓝 x] g)
    (hb : ∀ᶠ J in atTop, ∑ k ∈ Finset.range J, a k ≤ C) :
    MemX g ∧ w * xNorm g ≤ 4*C := by
  have hs := xNorm_partial f (fun k => (hf k).1)
  have hc : ∀ᶠ J in atTop, xNorm (∑ k ∈ Finset.range J, f k) ≤ C / w := by
    filter_upwards [hb] with J hJ
    refine (hs J).2.trans ?_
    rw [le_div_iff₀ hw,mul_comm,Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ => (hf k).2).trans hJ
  obtain ⟨hm,hu⟩ := xNorm_limit (f := fun J => ∑ k ∈ Finset.range J, f k)
    (fun J => (hs J).1) hg hc
  rw [← mul_div_assoc,le_div_iff₀ hw,mul_comm] at hu
  exact ⟨hm,hu⟩

end BoltzmannBlowup.Fluid.Pulse
