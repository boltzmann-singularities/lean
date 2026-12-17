module

public import Boltzmann.Geometry.Envelope
public import Boltzmann.Construction.Weight

/-!
# Estimates along characteristics

Section 3, Lemma 2 (`lem:geometry`). The proposition `GeometryEstimates`
collects the entire statement, with explicit numerical constants for both
velocity derivatives in `TransportEstimate`. The theorem
`geometryEstimates_holds` supplies the witnesses `collisionWeight` and
`phi`. In the cutoff case the large-jump integral at δ = 0 is added to the
explicit weight that already controls the ordinary integral.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped ContDiff ENNReal

/-- Bounded primitive, absolutely continuous on every free line, with
positive lower transport bound and analytic velocity dependence.
The derivative estimates use the operator norms of the first two
iterated Fréchet derivatives. -/
def TransportEstimate (Z Φ : Gas) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 1 ≤ Φ t x v ∧ Φ t x v ≤ 9) ∧
  (∀ y v, AbsolutelyContinuousOnInterval (fun t => Φ t (y + t • v) v) 0 2) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, t ≠ 1 → ∀ y v,
    DifferentiableAt ℝ (fun r => Φ r (y + r • v) v) t ∧
    c * Z t (y + t • v) v ≤ deriv (fun r => Φ r (y + r • v) v) t) ∧
  (∀ t x, ContDiff ℝ ω (Φ t x)) ∧
  (∀ t x v, ‖iteratedFDeriv ℝ 1 (Φ t x) v‖ ≤ 3 / bracket v) ∧
  (∀ t x v, ‖iteratedFDeriv ℝ 2 (Φ t x) v‖ ≤ 10 / bracket v ^ 2)

/-- The formula in `eq:phi` satisfies the full transport estimate. -/
theorem transportEstimate_holds {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) :
    TransportEstimate (E η) (phi η) := by
  refine ⟨fun _ ht => phi_bounds hη ht, phi_ac hη,
    ⟨(1 - η) / 2, by linarith, fun t ht y v => ?_⟩, phi_velocity_contDiff η,
    phi_velocity_gradient hη₀ hη, phi_velocity_hessian hη₀ hη⟩
  exact ⟨(hasDerivAt_phi ht η y v).differentiableAt, phi_transport hη₀ hη ht y v⟩

/-- The envelope of Lemma 2 and the weight used in the construction agree. -/
theorem envelope_eq_collisionWeight (p γ : ℝ) {s : ℝ} {N : Bool} (A : AngularLaw s N) :
    envelope p γ A = collisionWeight p γ s A := by
  cases N
  · rfl
  · rw [envelope_noncutoff, collisionWeight_noncutoff]


/-- Estimating both collision integrals by one weight. The ordinary bound
includes absolute convergence. The large-jump bound is a finite upper bound
on the nonnegative Lebesgue integral. The two estimates omit the focus only
when k = 0, and the cutoff estimate includes a zero lower threshold. -/
def CharacteristicBounds (p γ : ℝ) {s : ℝ} {N : Bool} (A : AngularLaw s N) (Z : Gas) : Prop :=
  (∀ t x v, 1 ≤ Z t x v) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ y v,
    IntegralBound (fun t => Z t (y + t • v) v) C (volume.restrict (Icc (0 : ℝ) 2))) ∧
  (1 ≤ k p γ s → ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
    Z t x v ≤ C * bracket v) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, (k p γ s = 0 → t ≠ 1) → ∀ x v,
    IntegralBound (ordinary γ (sigma p γ s N) (ell p γ s) p t x v) (C * Z t x v) volume) ∧
  (∀ δ : ℝ, 0 ≤ δ → (N = true → 0 < δ) →
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, (k p γ s = 0 → t ≠ 1) → ∀ x v,
      large A.μ δ p γ (ell p γ s) t x v ≤ ENNReal.ofReal (C * Z t x v))

/-- The common explicit weight satisfies all the integral estimates. -/
theorem characteristicBounds_holds {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (A : AngularLaw s N) : CharacteristicBounds p γ A (collisionWeight p γ s A) := by
  rw [← envelope_eq_collisionWeight]
  exact ⟨one_le_envelope _ _ _, envelope_line_bound hp A, envelope_le hp A,
    ordinary_envelope hp A, fun _ => large_envelope hp A⟩

/-- Lemma 2, including the primitive in the non-cutoff case. -/
def GeometryEstimates (p γ : ℝ) {s : ℝ} {N : Bool} (A : AngularLaw s N) : Prop :=
  ∃ Z : Gas, CharacteristicBounds p γ A Z ∧ (N = true → ∃ Φ : Gas, TransportEstimate Z Φ)

/-- Section 3, `lem:geometry`, with a common weight for all admissible δ. -/
theorem geometryEstimates_holds {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (A : AngularLaw s N) : GeometryEstimates p γ A := by
  refine ⟨collisionWeight p γ s A, characteristicBounds_holds hp A, fun hN => ?_⟩
  subst N
  rw [collisionWeight_noncutoff]
  exact ⟨phi (eta p γ s), transportEstimate_holds hp.eta_nonneg hp.eta_lt_one⟩

end Boltzmann.Geometry
