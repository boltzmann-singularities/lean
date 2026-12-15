module

public import BoltzmannBlowup.Regularity.PhaseFrechet
public import BoltzmannBlowup.Regularity.Remainder

/-!
# Phase derivatives of the nonlinear correction

For the Sobolev part of Theorem 1 (`theo:main`, §2.5), apply the mixed
increment criterion to the solution in characteristic coordinates and
subtract the analytic initial term. Joint continuity of the resulting
Fréchet derivatives includes the initial time, as expressed by
`residue_frechet_smooth`.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannBlowup.Regular

/-- Every phase derivative of the nonlinear correction is jointly
continuous on the closed slab, and every time slice is smooth. -/
theorem residue_frechet_smooth {k : Kernel} {d T : ℝ} {f : Gas}
    (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (hT : T < 1) :
    (∀ i : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ i (residue k d f p.1) p.2)
      (Icc 0 T ×ˢ univ)) ∧ ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (residue k d f t) := by
  let S := fun p : ℝ × Phase => (p.1,p.2.1 + p.1 • p.2.2,p.2.2)
  have hs : Continuous S := by unfold S; fun_prop
  have hm : MapsTo S (Icc 0 T ×ˢ univ) (Icc 0 2 ×ˢ univ) := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans (by linarith)⟩,mem_univ _⟩
  have hc' : ContinuousOn (fun p : ℝ × Phase => moving f p.1 p.2) (Icc 0 T ×ˢ univ) :=
    hc.comp hs.continuousOn hm
  obtain ⟨h₁,h₂⟩ := phase_frechet_smooth hc' (phase_difference_bound hf hT)
  let D := fun z : Phase => datum k d z.1 z.2
  have hD : ContDiff ℝ ∞ D := (datum_analytic k d).contDiff
  refine ⟨fun i => ?_, fun t ht => (h₂ t ht).sub hD⟩
  have hDi : ContDiff ℝ i D := contDiff_infty.mp hD i
  have hD' : Continuous (iteratedFDeriv ℝ i D) := hDi.continuous_iteratedFDeriv le_rfl
  refine ((h₁ i).sub (hD'.comp continuous_snd).continuousOn).congr fun p hp => ?_
  exact iteratedFDeriv_sub_apply (contDiff_infty.mp (h₂ p.1 hp.1) i).contDiffAt hDi.contDiffAt

end BoltzmannBlowup.Regular
