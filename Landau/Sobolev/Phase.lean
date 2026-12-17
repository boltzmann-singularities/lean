module

public import Landau.Data.Statements
public import Landau.Sobolev.Bessel

/-!
# Hilbert realisation of phase space and its classical H² norm

Section 4.1 of Theorem 1 (`theo:main`). The PDE estimates use the max
norm on the product. Mathlib's Fourier transform uses the Euclidean norm.
The canonical linear equivalence preserves volume and is contracting from
the latter to the former. `Realises` specifies the actual distribution
associated to a phase function, ruling out a mere abstract isomorphism of
the two function spaces.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Landau

/-- The Euclidean model of the six-dimensional phase space. -/
abbrev HilbertPhase := WithLp 2 Phase

/-- Mathlib's Fourier-defined Bessel potential space of order two. -/
abbrev H2 := BesselPotentialSpace HilbertPhase ℂ 2 2

/-- Complex-valued function on Euclidean phase space induced by a real-valued field. -/
def complexLift (F : Phase → ℝ) (q : HilbertPhase) : ℂ := F q.ofLp

/-- The actual L² function and the underlying distribution of the H²
element must agree. -/
def Realises (F : Phase → ℝ) (u : H2) : Prop :=
  ∃ h : MemLp (complexLift F) 2, u.toDistr = ((h.toLp (complexLift F)) : 𝓢'(HilbertPhase, ℂ))

/-- The Sobolev realisation acts by integration of the original function
against arbitrary Schwartz test functions. -/
theorem Realises.apply {F : Phase → ℝ} {u : H2} (h : Realises F u)
    (φ : 𝓢(HilbertPhase, ℂ)) :
    u.toDistr φ = ∫ q : HilbertPhase, φ q * (F q.ofLp : ℂ) := by
  obtain ⟨hm,h⟩ := h
  rw [h, Sobolev.distribution_apply]
  rfl

/-- A function has at most one such Sobolev realisation. -/
theorem Realises.unique {F : Phase → ℝ} {u v : H2} (hu : Realises F u) (hv : Realises F v) :
    u = v := by
  obtain ⟨_,hu⟩ := hu
  obtain ⟨_,hv⟩ := hv
  exact BesselPotentialSpace.ext (hu.trans hv.symm)

/-- Taking the difference of representatives gives the representative
of the pointwise difference. -/
theorem Realises.sub {F G : Phase → ℝ} {u v : H2} (hu : Realises F u) (hv : Realises G v) :
    Realises (F - G) (u - v) := by
  obtain ⟨hF,hu⟩ := hu
  obtain ⟨hG,hv⟩ := hv
  have he : complexLift (F - G) = complexLift F - complexLift G := by
    ext q
    simp [complexLift]
  unfold Realises
  rw [he]
  refine ⟨hF.sub hG, ?_⟩
  rw [BesselPotentialSpace.toDistr_sub, hu, hv, MemLp.toLp_sub hF hG]
  exact (map_sub (Lp.toTemperedDistributionCLM ℂ volume 2) _ _).symm

/-- Direct expression for the classical order-j L² quantity in Section 4.1. -/
def derivativeL2 (j : ℕ) (F : Phase → ℝ) : ℝ :=
  Real.sqrt (∫ q, ‖iteratedFDeriv ℝ j F q‖ ^ 2 ∂volume.prod volume)

/-- Smoothness and the classical integral assumptions sufficient for H². -/
structure ClassicalH2 (F : Phase → ℝ) : Prop where
  /-- Twice continuously differentiable, hence all derivatives are measurable. -/
  regular : ContDiff ℝ 2 F
  /-- Classical square-integrability through order two. -/
  integrable : ∀ j : ℕ, j ≤ 2 →
    Integrable (fun q => ‖iteratedFDeriv ℝ j F q‖ ^ 2) (volume.prod volume)

namespace Sobolev

/-- Canonical linear equivalence from the Hilbert model to the product. -/
def toPhase : HilbertPhase →L[ℝ] Phase :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Vel Vel).toContinuousLinearMap

/-- Evaluation of the phase map. -/
@[simp] theorem toPhase_apply (q : HilbertPhase) : toPhase q = q.ofLp := rfl

/-- A unit vector for the Euclidean norm has product max norm at most one. -/
theorem norm_ofLp_le (q : HilbertPhase) : ‖q.ofLp‖ ≤ ‖q‖ := by
  rw [Prod.norm_def]
  exact max_le (WithLp.norm_fst_le Vel q) (WithLp.norm_snd_le Vel q)

/-- There are six coordinates in the Euclidean phase space. -/
theorem finrank_phase : Module.finrank ℝ HilbertPhase = 6 := by
  rw [(WithLp.linearEquiv 2 ℝ Phase).finrank_eq]
  simp [Phase, Vel]

/-- The volume used to measure the L² quantities agrees with Euclidean volume. -/
theorem phase_measurePreserving :
    MeasurePreserving toPhase volume (volume.prod volume) :=
  WithLp.volume_preserving_ofLp Vel Vel

/-- Integrals are unchanged by switching between the two phase models. -/
theorem integral_phase (u : Phase → ℝ) :
    (∫ x : HilbertPhase, u x.ofLp) = ∫ q, u q ∂volume.prod volume :=
  phase_measurePreserving.integral_comp (MeasurableEquiv.toLp 2 Phase).symm.measurableEmbedding u

/-- The complex lift preserves pointwise absolute values. -/
theorem complexLift_norm (F : Phase → ℝ) (q : HilbertPhase) :
    ‖complexLift F q‖ = |F q.ofLp| := by simp [complexLift]

/-- The complex lift is a composition of a linear map, a scalar function
and the isometric inclusion of the reals into the complex numbers. -/
theorem complexLift_differentiable {F : Phase → ℝ} (hF : Differentiable ℝ F) :
    Differentiable ℝ (complexLift F) :=
  Complex.ofRealCLM.differentiable.comp (hF.comp toPhase.differentiable)

/-- Differentiation of the lift along a Euclidean phase direction. -/
theorem fderiv_complexLift {F : Phase → ℝ} (hF : Differentiable ℝ F) (q m : HilbertPhase) :
    fderiv ℝ (complexLift F) q m = Complex.ofReal (fderiv ℝ F q.ofLp m.ofLp) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp q
    ((hF (toPhase q)).hasFDerivAt.comp q toPhase.hasFDerivAt)
  exact congrArg (fun L : HilbertPhase →L[ℝ] ℂ => L m) h.fderiv

end Sobolev
end Landau
