module

public import BoltzmannBlowup.Phase.DifferenceSum
public import BoltzmannBlowup.Phase.Euclidean
public import BoltzmannBlowup.Regularity.Weights

/-!
# From phase differences to the fractional Sobolev energy

Theorem 1 (`theo:main`, §2.5) needs an H^s estimate on the integrated
collision term and its differences in time. `phase_difference_bound`
obtains both membership and an explicit uniform estimate from finite
differences. The Fourier transform on phase space uses the two partial
transforms of §2.1, identified with a single Euclidean transform.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannBlowup

open PhaseDifference

private theorem increment_phase_eq (g : Vel × Vel → ℝ) (e : EuclideanPhase)
    (h : ℝ) (j : ℕ) (z : EuclideanPhase) :
    increment (fun x : EuclideanPhase => (g x.ofLp : ℂ)) (h • e) j z =
      (Regular.diff g (List.replicate j (h • e.ofLp)) z.ofLp : ℂ) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    simp only [increment, List.replicate_succ, Regular.diff, ih, WithLp.ofLp_add,
      WithLp.ofLp_smul, Complex.ofReal_sub]

private theorem integral_ofLp (G : Vel × Vel → ℝ) :
    (∫ z : EuclideanPhase, G z.ofLp) = ∫ x, G x ∂volume.prod volume :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Vel Vel).integral_comp' G

/-- A bounded L² quotient of order `j` in every unit direction implies
H^s for every `0 ≤ s ≤ j` on the phase space, with a constant independent
of the function. The bound therefore also applies to differences of
slices at two distinct times. -/
theorem phase_difference_bound (j : ℕ) (s : ℝ) (_hs : 0 ≤ s) (hsj : s ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Vel × Vel → ℝ) (K : ℝ), Measurable g →
      Integrable g (volume.prod volume) →
      Integrable (fun z => ‖g z‖ ^ 2) (volume.prod volume) → 0 ≤ K →
      (∀ e : Vel × Vel, ‖e‖ ≤ 1 → ∀ h : ℝ, 0 < h → h ≤ 1 →
        (∫ z, |Regular.diff g (List.replicate j (h • e)) z| ^ 2 ∂volume.prod volume) ≤
          K * h ^ (2 * j)) →
      IntegrablePhaseSobolev s g ∧
      (∫ p, phaseWeight s p * ‖phaseFourier (fun z => (g z : ℂ)) p‖ ^ 2
        ∂volume.prod volume) ≤ C * (K + ∫ z, ‖g z‖ ^ 2 ∂volume.prod volume) := by
  obtain ⟨C,hC,hE⟩ := euclidean_bound EuclideanPhase j s hsj
  refine ⟨C,hC,?_⟩
  intro g K hm hi h₂ hK hb
  let F : EuclideanPhase → ℂ := fun z => (g z.ofLp : ℂ)
  have hm' : Measurable (fun z => (g z : ℂ)) := Complex.continuous_ofReal.measurable.comp hm
  have hi' : Integrable (fun z => (g z : ℂ)) (volume.prod volume) := hi.ofReal
  have hF : Integrable F := (WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable hi'
  have hF₂ : Integrable (fun z => ‖F z‖ ^ 2) := by
    simp only [F, Complex.norm_real]
    exact (WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable h₂
  have heq : (∫ z, ‖F z‖ ^ 2) = ∫ z, ‖g z‖ ^ 2 ∂volume.prod volume := by
    simp only [F, Complex.norm_real]
    exact integral_ofLp (fun z => ‖g z‖ ^ 2)
  have hq (e : EuclideanPhase) (he : ‖e‖ ≤ 1) (h : ℝ) (hh : 0 < h) (hu : h ≤ 1) :
      (∫ z, ‖increment F (h • e) j z‖ ^ 2) ≤ K * h ^ (2*j) := by
    have he' : ‖e.ofLp‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le ((WithLp.norm_fst_le Vel e).trans he) ((WithLp.norm_snd_le Vel e).trans he)
    simp only [F, increment_phase_eq, Complex.norm_real, Real.norm_eq_abs]
    exact (integral_ofLp
      (fun z => |Regular.diff g (List.replicate j (h • e.ofLp)) z| ^ 2)).le.trans
      (hb e.ofLp he' h hh hu)
  obtain ⟨hI,hbound⟩ := hE F K hF hF₂ hK hq
  refine ⟨⟨hi, (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr h₂,
    (phase_energy_iff hm' hi' s).mpr hI⟩, ?_⟩
  rw [phase_energy_eq hm' hi' s, ← heq]
  exact hbound

end BoltzmannBlowup
