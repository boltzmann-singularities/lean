module

public import Boltzmann.Spherical.Kernel
public import Boltzmann.Spherical.Absolute
public import Boltzmann.Spherical.Measure

/-!
# Signed collision values before and after folding the sphere

Section 1, `eq:boltz` (1.1). The original integral on the sphere agrees with the
polar-angle formulation at each finite truncation. In the noncutoff
case we pass to the limit only after this identification.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open MeasureTheory Set Filter Topology
open scoped Real

/-- The absolutely convergent signed integral on velocity space times the sphere
equals the integral in polar angle, with the azimuthal average taken first. -/
theorem Q_eq {b : ℝ → ℝ} {h γ : ℝ} {f : Vel → ℝ} {v : Vel}
    (hb : Measurable b) (hn : Nonnegative b) (hf : Continuous f)
    (hi : SignedIdentity b h) (H : Finite γ b h f v) :
    Q γ b h f v = BoltzmannChallenge.Q γ (polarMeasure b h) f v := by
  have hs := H.integrable hb hn hf
  unfold events at hs
  rw [Q, events, integral_prod _ hs, BoltzmannChallenge.Q]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume v] with w hw
  have hc : Continuous (jump f v w) := by
    unfold jump postV postW
    fun_prop
  simp only [weight, mul_assoc]
  rw [integral_const_mul, hi _ (sub_ne_zero.mpr hw.symm) _ hc (even_scattering_jump f v w)]
  rfl

/-- The spherical and polar collision values agree, both at full cutoff
and in the limit of positive symmetric angular truncations. -/
theorem agreement_of_identities (γ : ℝ) {b : ℝ → ℝ} {N : Bool}
    (hb : Measurable b) (hn : Nonnegative b)
    (hi : ∀ h ∈ (if N then Ioc (0 : ℝ) (π / 2) else {0}),
      AngularIdentity b h ∧ SignedIdentity b h) : Agreement γ N b := by
  intro f hf v q
  unfold Value BoltzmannChallenge.CollisionValue
  cases N with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hi ⊢
    obtain ⟨ha, hs⟩ := hi 0 rfl
    rw [← polarMeasure_zero b, ← finite_iff hb hn hf ha]
    refine and_congr_right fun H => ?_
    rw [Q_eq hb hn hf hs H]
  | true =>
    simp only [ite_true] at hi ⊢
    refine Iff.trans ?_ (and_congr_left' (forall_congr' fun h =>
      forall_congr' fun hh => finite_iff hb hn hf (hi h hh).1))
    refine and_congr_right fun H => tendsto_congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (half_pos Real.pi_pos)] with h hh
    exact Q_eq hb hn hf (hi h hh).2 (H h hh)

end Boltzmann.Spherical
