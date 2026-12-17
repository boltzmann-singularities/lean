module

public import Boltzmann.Spherical.Kernel

/-!
# An even full-sphere cross section for every folded angular law

Section 1, `eq:boltz` (1.1). Share the folded cross section equally
between the two hemispheres. The two contributions at the equator
recover the prescribed density there as well. For Lebesgue measurable
densities, `exists_lift` gives a Borel cross section whose folded
density agrees almost everywhere on the physical interval.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open MeasureTheory Set
open scoped Real

variable {p γ s : ℝ} {N : Bool} (L : AngularLaw s N)

/-- An even choice of differential cross section before folding the sphere. -/
def lift (c : ℝ) : ℝ := L.folded |c| / 2

/-- The full-sphere cross section is Borel measurable. -/
theorem measurable_lift : Measurable (lift L) :=
  (L.measurable_folded.comp continuous_abs.measurable).div_const 2

/-- The cross section is nonnegative on the open interval of cosines. -/
theorem lift_nonnegative : Nonnegative (lift L) := by
  intro c hc
  have h : 0 ≤ |c| ∧ |c| < 1 := ⟨abs_nonneg _, abs_lt.mpr hc⟩
  have hθ : Real.arccos |c| ∈ Ioc (0 : ℝ) (π / 2) :=
    ⟨Real.arccos_pos.mpr h.2, Real.arccos_le_pi_div_two.mpr h.1⟩
  have hs := Real.sin_nonneg_of_mem_Icc
    (show Real.arccos |c| ∈ Icc (0 : ℝ) π from ⟨hθ.1.le, Real.arccos_le_pi _⟩)
  rw [lift, AngularLaw.folded, ite_eq_left h]
  exact div_nonneg (div_nonneg (L.nonneg _ hθ) (by positivity)) (by norm_num)

/-- Antipodal directions have equal weights. -/
theorem even_lift : Function.Even (lift L) := by
  intro c
  rw [lift, abs_neg, lift]

/-- Folding recovers the given density at every physical angle, including π/2. -/
theorem density_lift {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) :
    density (lift L) θ = L.β θ := by
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π / 2)) (π / 2) from
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  rw [density, even_lift L, lift, abs_of_nonneg hc, add_halves, L.folded_eq hθ]

/-- An admissible density specified up to null sets admits a measurable
nonnegative even cross section in the original sphere variables. -/
theorem exists_lift {β : ℝ → ℝ} (hp : Parameters p γ s N)
    (hm : AEMeasurable β angleVolume) (hβ : ∀ᵐ θ ∂angleVolume, 0 ≤ β θ)
    (hn : N = true → BoltzmannChallenge.AngularNoncutoff β s)
    (hc : N = false → BoltzmannChallenge.AngularCutoff β) :
    ∃ b : ℝ → ℝ, Measurable b ∧ Nonnegative b ∧ Function.Even b ∧
      density b =ᵐ[angleVolume] β := by
  obtain ⟨A, he, _, _⟩ := AngularLaw.exists_representative hp hm hβ hn hc
  refine ⟨lift A, measurable_lift A, lift_nonnegative A, even_lift A, ?_⟩
  apply Filter.EventuallyEq.trans _ he
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hθ => density_lift A hθ

end Boltzmann.Spherical
