module

public import BoltzmannBlowup.Fluid.Spectral.Main
public import BoltzmannBlowup.Fluid.LerayEntropy.Jump
public import BoltzmannBlowup.Fluid.Spectral.PairNorm

/-!
# Linearised collision energy on velocity space

In §2.2 (`sec:regular`) the gap occurs in the scalar product
of the velocity operator with the fluctuation itself. We identify the
operator on arbitrary velocity L² representatives and its exact factor
of one quarter in front of the squared pre-post collision difference.
`projection_iff` identifies the five-mode projection uniquely by
orthogonality, and `velocity_gap` and `inner_gap` are the integral and
Hilbert-space versions of the bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy BoltzmannBlowup.Fluid.Regular

/-- The linearised operator 𝓛 in the square-root fluctuation variables. -/
def L (f : Vel → ℝ) (v : Vel) : ℝ := -2 * Γ sqrtM f v

variable {f g : Vel → ℝ} {A : ℝ}

/-- The projection is the unique element of the span of the orthonormal
mass, momentum and centred energy modes with orthogonal error. -/
theorem projection_iff (hf : MemLp f 2 volume) :
    g = Spectral.P f ↔
      (∃ c : Fin 5 → ℝ, g = fun v => ∑ i, c i * Spectral.basis i v) ∧
      ∀ i, (∫ v, Spectral.basis i v * (f v - g v)) = 0 := by
  constructor
  · rintro rfl
    exact ⟨⟨fun i => ∫ w, Spectral.basis i w * f w,rfl⟩,Spectral.P_orthogonal hf⟩
  rintro ⟨⟨c,hc⟩,ho⟩
  have hg : Spectral.P g = g := by rw [hc,Spectral.P_fixed]
  have hm : MemLp g 2 volume := hg ▸ Spectral.P_memLp g
  refine hg.symm.trans ?_
  funext v
  refine Finset.sum_congr rfl fun i _ => congrArg (· * Spectral.basis i v) ?_
  specialize ho i
  simp_rw [mul_sub] at ho
  rw [integral_sub (f := fun v => Spectral.basis i v * f v)
    (g := fun v => Spectral.basis i v * g v) ((Spectral.basis_memLp i).integrable_mul hf)
    ((Spectral.basis_memLp i).integrable_mul hm)] at ho
  exact (sub_eq_zero.mp ho).symm

/-- The two Gaussian factors in the linearisation cost at most four in norm. -/
theorem L_square (hf : SquareBound volume f A) : SquareBound volume (L f) (16 * A) :=
  ((unit_sqrtM.gamma hf).scale (-2)).widen (by linarith)

/-- Exact bilinear scalar product identity for the linearised operator. -/
theorem velocity_pair (hf : SquareBound volume f A) (hg : MemLp g 2 volume) :
    (∫ v, g v * L f v) =
      (∫ p, Spectral.jump g p * Spectral.jump f p ∂collisionVolume) / 4 := by
  simp_rw [L,mul_left_comm (g _) (-2:ℝ),LerayEntropy.jump_linear f,
    mul_left_comm (Spectral.jump g _) (2:ℝ)]
  rw [integral_const_mul,integral_const_mul,LerayEntropy.jump_pairing hg unit_sqrtM hf]
  ring

/-- In particular, the collision form is nonnegative and its kernel is the
space of projected velocity functions. -/
theorem velocity_form (hf : SquareBound volume f A) :
    (∫ v, f v * L f v) = Spectral.dirichlet f / 4 := by
  rw [velocity_pair hf hf.memLp]
  simp only [Spectral.dirichlet,sq]

/-- The scalar product vanishes precisely on the Gaussian collision modes. -/
theorem velocity_kernel (hf : SquareBound volume f A) :
    (∫ v, f v * L f v) = 0 ↔ f =ᵐ[volume] Spectral.P f := by
  rw [velocity_form hf,div_eq_zero_iff]
  constructor
  · intro h
    exact Spectral.rigidity hf.meas hf.memLp (h.resolve_right (by norm_num))
  intro h
  left
  unfold Spectral.dirichlet
  rw [integral_congr_ae (g := fun _ => (0:ℝ)) ((LerayEntropy.jump_ae h).mono
    (fun p hp => by simp [hp,Spectral.jump_P]))]
  exact integral_zero _ _

/-- Coercivity constant for the linearised velocity operator. -/
def Gap (c : ℝ) : Prop :=
  ∀ {f : Vel → ℝ} {A : ℝ}, SquareBound volume f A →
    c * (∫ v, (f v - Spectral.P f v)^2) ≤ ∫ v, f v * L f v

/-- Velocity spectral gap in the normalization of the energy identity. -/
theorem velocity_gap : ∃ c > (0:ℝ), Gap c := by
  obtain ⟨C,hC,h⟩ := Spectral.gap
  refine ⟨(4*C)⁻¹,by positivity,fun {f A} hf => ?_⟩
  rw [velocity_form hf,inv_mul_le_iff₀ (by positivity)]
  exact (h hf.meas hf.memLp).trans_eq (by unfold Spectral.dirichlet; ring)

/-- Unweighted Hilbert space of velocity fluctuations. -/
abbrev Velocity := Lp ℝ 2 (volume : Measure Vel)

/-- The representative of a velocity L² class with its own squared norm. -/
theorem velocity_square (u : Velocity) : SquareBound volume (⇑u) (‖u‖^2) := by
  have he := LerayEntropy.norm_square (Lp.memLp u)
  simp only [Lp.toLp_coeFn] at he
  exact ⟨(Lp.stronglyMeasurable u).measurable,(Lp.memLp u).integrable_sq,he.symm.le⟩

/-- The orthogonal projection on velocity classes. -/
def projection (u : Velocity) : Velocity := (Spectral.P_memLp u).toLp (Spectral.P u)

/-- The linearised collision integral on velocity classes. -/
def operator (u : Velocity) : Velocity := (L_square (velocity_square u)).memLp.toLp (L u)

/-- Hilbert-space formulation of the cut-off spectral gap. -/
theorem inner_gap : ∃ c > (0:ℝ), ∀ u : Velocity, c * ‖u - projection u‖^2 ≤ ⟪operator u,u⟫ := by
  obtain ⟨c,hc,h⟩ := velocity_gap
  refine ⟨c,hc,fun u => ?_⟩
  have hm := Lp.memLp u
  have hd := LerayEntropy.norm_square (hm.sub (Spectral.P_memLp u))
  rw [MemLp.toLp_sub hm (Spectral.P_memLp u),Lp.toLp_coeFn] at hd
  have hp := LerayEntropy.pairing hm (L_square (velocity_square u)).memLp
  rw [Lp.toLp_coeFn] at hp
  rw [real_inner_comm,operator,projection,hd,hp]
  exact h (velocity_square u)

end BoltzmannBlowup.Fluid.GapEnergy
