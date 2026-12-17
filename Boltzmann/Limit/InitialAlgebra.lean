module

public import Boltzmann.Limit.Kernel
public import Boltzmann.Data.Gaussian
public import Boltzmann.Geometry.Phi

/-!
# Polynomial coefficients of commuted initial data

At the focus the transported coordinate is just position. For §4 we
differentiate the profiles in `eq:data` there and transport the answer
back. All coefficients are polynomials in the position, the normalised
velocity, the inverse velocity bracket and the scaled cutoff variable
`τ² V²`. Setting `τ = 0` gives the untruncated profile. The polynomial
description makes the constants independent of the cutoff radius.

Equation (1.2) (`eq:data`). See `Initial.Poly.flow_bracket` and `Initial.Poly.differentiate`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Initial

open Fast Geometry
open scoped ContDiff RealInnerProductSpace

/-- A coefficient indexed by inverse cutoff radius and evaluated on phase space. -/
abbrev Factor := ℝ → Vel × Vel → ℝ

/-- The dilation-invariant cutoff argument when the radius is scaled simultaneously. -/
def cutoffPower (τ : ℝ) (z : Vel × Vel) := τ ^ 2 * bracket z.2 ^ 2

/-- The scalar polynomial algebra for factors multiplying the density. -/
inductive Poly : Factor → Prop where
  | scalar (c : ℝ) : Poly (fun _ _ => c)
  | position (i : Fin 3) : Poly (fun _ z => z.1 i)
  | velocity (i : Fin 3) : Poly (fun _ z => z.2 i / bracket z.2)
  | reciprocal : Poly (fun _ z => (bracket z.2)⁻¹)
  | cutoff : Poly cutoffPower
  | add {f g : Factor} : Poly f → Poly g → Poly (fun r z => f r z + g r z)
  | mul {f g : Factor} : Poly f → Poly g → Poly (fun r z => f r z * g r z)

namespace Poly

variable {f g : Factor}

/-- A change of sign preserves the algebra. -/
theorem neg (h : Poly f) : Poly (fun r z => -f r z) := by
  simpa using (scalar (-1)).mul h

/-- A difference of polynomial factors. -/
theorem sub (hf : Poly f) (hg : Poly g) : Poly (fun r z => f r z - g r z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sums preserve the algebra. -/
theorem sum {ι : Type*} (s : Finset ι) (F : ι → Factor) (h : ∀ i, Poly (F i)) :
    Poly (fun r z => ∑ i ∈ s, F i r z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scalar 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- Velocity growth is measured relative to the bracket, including for rotations. -/
theorem direction_velocity (Z : TransportField) (i : Fin 3) :
    Poly (fun _ z => (Z.dir 1 z).2 i / bracket z.2) := by
  cases Z with
  | space j => simpa [TransportField.dir] using scalar 0
  | boost j =>
    simpa only [TransportField.dir, div_eq_mul_inv] using (scalar (coord j i)).mul reciprocal
  | scale => exact velocity i
  | rotate j k =>
    have h := ((velocity j).mul (scalar (coord k i))).sub ((velocity k).mul (scalar (coord j i)))
    convert h using 1
    funext r z
    simp only [TransportField.dir, rotationDir, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- At the focus the position component of any tangent field is affine in position. -/
theorem direction_position (Z : TransportField) (i : Fin 3) :
    Poly (fun _ z => (Z.dir 1 z).1 i) := by
  cases Z with
  | space j => exact scalar (coord j i)
  | boost j => exact scalar (((1 : ℝ) • coord j : Vel) i)
  | scale => exact position i
  | rotate j k =>
    exact ((position j).mul (scalar (coord k i))).sub ((position k).mul (scalar (coord j i)))

/-- Derivative of log V along a tangent field. -/
def logSlope (Z : TransportField) (z : Vel × Vel) : ℝ :=
  ⟪z.2, (Z.dir 1 z).2⟫ / bracket z.2 ^ 2

/-- The logarithmic derivative is polynomial in normalised velocity components. -/
theorem logSlope_mem (Z : TransportField) : Poly (fun _ => logSlope Z) := by
  have h := sum Finset.univ
    (fun i => fun (_ : ℝ) (z : Vel × Vel) =>
      z.2 i / bracket z.2 * ((Z.dir 1 z).2 i / bracket z.2))
    (fun i => (velocity i).mul (direction_velocity Z i))
  convert h using 1
  funext r z
  simp only [logSlope, PiLp.inner_apply, Real.inner_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The Gaussian exponent including the velocity cutoff, before the bracket power. -/
def exponent (p : ℝ) (r : ℝ) (z : Vel × Vel) : ℝ :=
  -‖z.1‖ ^ 2 - tilt p * ⟪z.2, z.1⟫ / bracket z.2 - cutoffPower r z

/-- All parts of the exponent are polynomial in the indicated variables. -/
theorem exponent_mem (p : ℝ) : Poly (exponent p) := by
  have h₁ : Poly (fun _ z => ‖z.1‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Real.inner_apply]
    exact sum Finset.univ (fun i _ z => z.1 i * z.1 i)
      (fun i => (position i).mul (position i))
  have h₂ : Poly (fun _ z => ⟪z.2, z.1⟫ / bracket z.2) := by
    have h := sum Finset.univ (fun i _ z => z.2 i / bracket z.2 * z.1 i)
      (fun i => (velocity i).mul (position i))
    convert h using 1
    funext r z
    simp only [PiLp.inner_apply, Real.inner_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold exponent
  simp only [mul_div_assoc]
  exact (h₁.neg.sub ((scalar (tilt p)).mul h₂)).sub cutoff

private theorem flow_fst (Z : TransportField) (z : Vel × Vel) :
    HasDerivAt (fun a => (flow Z 1 a z).1) (Z.dir 1 z).1 0 := by
  have h := hasDerivAt_flow Z 1 0 z
  rw [flow_zero] at h
  exact (ContinuousLinearMap.fst ℝ Vel Vel).hasFDerivAt.comp_hasDerivAt 0 h

private theorem flow_snd (Z : TransportField) (z : Vel × Vel) :
    HasDerivAt (fun a => (flow Z 1 a z).2) (Z.dir 1 z).2 0 := by
  have h := hasDerivAt_flow Z 1 0 z
  rw [flow_zero] at h
  exact (ContinuousLinearMap.snd ℝ Vel Vel).hasFDerivAt.comp_hasDerivAt 0 h

/-- The logarithmic derivative gives the bracket derivative without denominators
outside the polynomial algebra. -/
theorem flow_bracket (Z : TransportField) (z : Vel × Vel) :
    HasDerivAt (fun a => bracket (flow Z 1 a z).2)
      (bracket z.2 * logSlope Z z) 0 := by
  have h := hasDerivAt_bracket (flow_snd Z z)
  rw [flow_zero] at h
  refine h.congr_deriv ?_
  have hv := (bracket_pos z.2).ne'
  unfold logSlope
  field_simp

/-- Differentiation at the focus acts inside the algebra, for every inverse radius. -/
theorem differentiate (hf : Poly f) (Z : TransportField) :
    ∃ g : Factor, Poly g ∧ ∀ r z,
      HasDerivAt (fun b => f r (flow Z 1 b z)) (g r z) 0 := by
  induction hf with
  | scalar c => exact ⟨_, scalar 0, fun _ _ => hasDerivAt_const _ _⟩
  | position i =>
    refine ⟨_, direction_position Z i, fun r z => ?_⟩
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (flow_fst Z z)
  | velocity i =>
    refine ⟨_, (direction_velocity Z i).sub ((velocity i).mul (logSlope_mem Z)), fun r z => ?_⟩
    have h : HasDerivAt (fun a => (flow Z 1 a z).2 i) ((Z.dir 1 z).2 i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (flow_snd Z z)
    have hv := (bracket_pos z.2).ne'
    have he := h.div (flow_bracket Z z) (by simpa only [flow_zero] using hv)
    refine he.congr_deriv ?_
    rw [flow_zero]
    field_simp
  | reciprocal =>
    refine ⟨_, (reciprocal.mul (logSlope_mem Z)).neg, fun r z => ?_⟩
    have hv := (bracket_pos z.2).ne'
    have he := (flow_bracket Z z).inv (by simpa only [flow_zero] using hv)
    refine he.congr_deriv ?_
    rw [flow_zero]
    field_simp
  | cutoff =>
    refine ⟨_, ((scalar 2).mul cutoff).mul (logSlope_mem Z), fun r z => ?_⟩
    have he := ((flow_bracket Z z).pow 2).const_mul (r ^ 2)
    refine he.congr_deriv ?_
    simp only [flow_zero, cutoffPower]
    ring
  | add _ _ ih₁ ih₂ =>
    obtain ⟨g₁, h₁, hd₁⟩ := ih₁
    obtain ⟨g₂, h₂, hd₂⟩ := ih₂
    exact ⟨_, h₁.add h₂, fun r z => (hd₁ r z).add (hd₂ r z)⟩
  | mul hf hg ih₁ ih₂ =>
    obtain ⟨g₁, h₁, hd₁⟩ := ih₁
    obtain ⟨g₂, h₂, hd₂⟩ := ih₂
    refine ⟨_, (h₁.mul hg).add (hf.mul h₂), fun r z => ?_⟩
    simpa only [flow_zero] using (hd₁ r z).fun_mul (hd₂ r z)

end Poly

end Boltzmann.Initial
