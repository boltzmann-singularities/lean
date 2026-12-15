module

public import BoltzmannBlowup.Fluid.LerayEntropy.Gram
public import BoltzmannBlowup.Fluid.LerayEntropy.Quadratic

/-!
# The dual of the Dirichlet form

We work with the isometric unweighted representatives obtained by
multiplying each test and each target mode by the square root of the
Maxwellian. The variational formula accounts for the normalization
of the transport coefficients in Remark 4 of `sec:conclude`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

variable {ι : Type*} [Fintype ι]

/-- Dirichlet form of a family of velocity functions, including the factor one eighth
of the velocity-exchange convention. -/
def dirichletForm (φ : ι → Vel → ℝ) := (∑ i, Spectral.dirichlet (φ i)) / 8

/-- Values attained in the Legendre transform of the Dirichlet form. -/
def dualValues (ψ : ι → Vel → ℝ) : Set ℝ :=
  {x | ∃ φ : ι → Vel → ℝ, (∀ i, MemLp (φ i) 2 volume) ∧
      x = (∑ i, ∫ v, φ i v * ψ i v) - dirichletForm φ}

/-- Legendre transform at a mode in the range of the linearised collision operator.
The maximum is attained there, as shown by `dirichlet_maximum`. -/
def dualDirichlet (ψ : ι → Vel → ℝ) : ℝ := sSup (dualValues ψ)

/-- Weak statement that the linearised collision operator maps `σ` to `ψ`. -/
def InverseMode (σ ψ : Vel → ℝ) : Prop :=
  MemLp σ 2 volume ∧ ∀ t, MemLp t 2 volume →
    (∫ p, Spectral.jump t p * Spectral.jump σ p ∂collisionVolume) =
      4 * ∫ v, t v * ψ v

/-- Value of the Dirichlet form on a mode with known collision image. -/
theorem InverseMode.energy {σ ψ : Vel → ℝ} (h : InverseMode σ ψ) :
    Spectral.dirichlet σ = 4 * ∫ v, σ v * ψ v := by
  simp only [Spectral.dirichlet,sq]
  exact h.2 _ h.1

/-- Bound the Legendre pairing by using a solution of the linearised equation. -/
theorem InverseMode.upper {σ ψ t : Vel → ℝ} (h : InverseMode σ ψ) (ht : MemLp t 2 volume) :
    (∫ v, t v * ψ v) - Spectral.dirichlet t / 8 ≤ (∫ v, σ v * ψ v) / 2 := by
  have h₁ := Spectral.jump_memLp ht
  have h₂ := Spectral.jump_memLp h.1
  have h₃ := sqTest_bound h₁ h₂
  rw [sqTest_integral h₁ h₂,h.2 t ht] at h₃
  change 2 * _ - Spectral.dirichlet σ ≤ Spectral.dirichlet t at h₃
  rw [h.energy] at h₃
  linarith

/-- The dual variational problem attains its supremum at the family of solutions of
the component linearised equations. -/
theorem dirichlet_maximum {σ ψ : ι → Vel → ℝ} (h : ∀ i, InverseMode (σ i) (ψ i)) :
    IsGreatest (dualValues ψ) ((∑ i, ∫ v, σ i v * ψ i v) / 2) := by
  constructor
  · refine ⟨σ,fun i => (h i).1,?_⟩
    unfold dirichletForm
    simp_rw [(h _).energy,← Finset.mul_sum]
    ring
  · rintro _ ⟨t,ht,rfl⟩
    unfold dirichletForm
    rw [Finset.sum_div,← Finset.sum_sub_distrib,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (h i).upper (ht i)

/-- Explicit evaluation of the dual form on a family in the range. -/
theorem dual_eq {σ ψ : ι → Vel → ℝ} (h : ∀ i, InverseMode (σ i) (ψ i)) :
    dualDirichlet ψ = (∑ i, ∫ v, σ i v * ψ i v) / 2 :=
  (dirichlet_maximum h).csSup_eq

end BoltzmannBlowup.Fluid.LerayEntropy
