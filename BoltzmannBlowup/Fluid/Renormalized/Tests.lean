module

public import BoltzmannBlowup.Fluid.Renormalized.Flight
public import BoltzmannBlowup.Fluid.Moments.Algebra

/-!
# Transport of compactly supported tests

The renormalised kinetic and local mass equations of Remark 4,
`sec:conclude`, differ in the velocity dependence of the test.
`Test.kinetic` and `Test.mass` give a common estimate, compact in
position with at most linear growth in velocity after transport.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

/-- A test and its characteristic derivative. Both are supported on
one compact set in the spatial variables. -/
structure Probe (ε : ℝ) (p q : ℝ → Phase → ℝ) : Prop where
  /-- Continuity of the test on spacetime. -/
  continuous : Continuous (Function.uncurry p)
  /-- Continuity of its derivative. -/
  derivative_cont : Continuous (Function.uncurry q)
  /-- Derivative along each free flight. -/
  derivative : ∀ t z, HasDerivAt (fun s => p s (flight ε s z)) (q t (flight ε t z)) t
  /-- Global bounds with a compact spatial support. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : Set Vel, IsCompact K ∧ ∀ t z,
    |p t z| ≤ C ∧ |q t z| ≤ C * bracket z.2 ∧
    (z.1 ∉ K → p t z = 0 ∧ q t z = 0)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pull back a compact test along the relevant projection of phase
space, preserving control of the characteristic derivative. -/
theorem Test.project {φ : ℝ × X → ℝ} (hφ : Test φ) (ε : ℝ)
    (P : Phase → X) (V : Vel → X) (R : X → Vel)
    (hp : Continuous P) (hv : Continuous V) (hr : Continuous R)
    (he : ∀ z, R (P z) = z.1)
    (hd : ∀ (t : ℝ) (z : Phase),
      HasDerivAt (fun s => P (flight ε s z)) (V z.2) t)
    (hn : ∀ v, ‖V v‖ ≤ |ε⁻¹| * ‖v‖) :
    Probe ε (fun t z => φ (t,P z)) (fun t z => fderiv ℝ φ (t,P z) (1,V z.2)) := by
  have h₁ : Continuous (fun p : ℝ × Phase => (p.1,P p.2)) := by fun_prop
  have h₂ : Continuous (fun p : ℝ × Phase => ((p.1,P p.2),((1 : ℝ),V p.2.2))) := by fun_prop
  refine ⟨hφ.1.continuous.comp h₁, (hφ.1.continuous_fderiv_apply one_ne_zero).comp h₂,
    fun t z => ?_, ?_⟩
  · have hh := (hasDerivAt_id' t).prodMk (hd t z)
    exact (hφ.1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (f := fun s => (s, P (flight ε s z))) hh
  obtain ⟨A,ha⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  obtain ⟨B,hb⟩ := (hφ.2.fderiv ℝ).exists_bound_of_continuous
    (hφ.1.continuous_fderiv one_ne_zero)
  have hA := (norm_nonneg _).trans (ha (0,0))
  have hB := (norm_nonneg _).trans (hb (0,0))
  let C := A + B * (1+|ε⁻¹|)
  refine ⟨C, by unfold C; positivity, (fun z : ℝ × X => R z.2) '' tsupport φ,
    hφ.2.isCompact.image (show Continuous (fun z : ℝ × X => R z.2) by fun_prop), fun t z => ?_⟩
  refine ⟨(ha (t,P z)).trans (le_add_of_nonneg_right (by positivity)),?_,?_⟩
  · have hm : ‖z.2‖ ≤ bracket z.2 := by
      nlinarith [bracket_sq z.2,bracket_pos z.2]
    have hbr := bracket_pos z.2
    have hw : ‖((1 : ℝ),V z.2)‖ ≤ (1 + |ε⁻¹|) * bracket z.2 := by
      rw [Prod.norm_def,norm_one,add_mul,one_mul]
      exact max_le ((Moments.bracket_one _).trans (le_add_of_nonneg_right (by positivity)))
        ((hn _).trans ((mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans
          (le_add_of_nonneg_left hbr.le)))
    refine ((fderiv ℝ φ (t,P z)).le_opNorm _).trans
      ((mul_le_mul (hb _) hw (norm_nonneg _) hB).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hbr.le
  · intro hz
    have ht : (t,P z) ∉ tsupport φ := fun h => hz ⟨(t,P z),h,he z⟩
    refine ⟨?_,by rw [fderiv_of_notMem_tsupport ℝ ht]; rfl⟩
    by_contra hh
    exact ht (subset_closure (Function.mem_support.mpr hh))

/-- The derivative of free transport in physical space. -/
theorem free_derivative (ε t : ℝ) (z : Phase) :
    HasDerivAt (fun s => freeX ε s z.1 z.2) (ε⁻¹ • z.2) t := by
  have h := (((hasDerivAt_id' t).div_const ε).smul_const z.2).const_add z.1
  rwa [one_div] at h

/-- A compactly supported test for the kinetic equation. -/
theorem Test.kinetic {φ : ℝ × Phase → ℝ} (hφ : Test φ) (ε : ℝ) :
    Probe ε (fun t z => φ (t,z)) (transport ε φ) := by
  refine hφ.project ε id (fun v => (ε⁻¹ • v,0)) Prod.fst
    continuous_id (by fun_prop) continuous_fst (fun _ => rfl)
    (fun t z => (free_derivative ε t z).prodMk (hasDerivAt_const t z.2)) ?_
  intro v
  simp [Prod.norm_def,norm_smul]
  positivity

/-- A test lifted from physical space for the mass equation. -/
theorem Test.mass {ψ : ℝ × Vel → ℝ} (hψ : Test ψ) (ε : ℝ) :
    Probe ε (fun t z => ψ (t,z.1)) (drift ε ψ) := by
  refine hψ.project ε Prod.fst (fun v => ε⁻¹ • v) id
    continuous_fst (by fun_prop) continuous_id (fun _ => rfl) (free_derivative ε) ?_
  intro v
  simp [norm_smul]

end BoltzmannBlowup.Fluid.Renormalized
