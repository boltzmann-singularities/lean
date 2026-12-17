module

public import Landau.Galerkin.Estimate
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Stability on a closed slab

In §3.1, the constants in the projected energy inequality can be fixed
before the projection and the source. We retain linear dependence on
the squared norm of the forcing. This gives both uniform bounds and
convergence when the source tends to zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Landau.Galerkin
open Linear (SpatiallySmooth)

variable {a b : ℝ} {Q K : Set Phase} {P : Projector Q}
  {V : Fin 3 → ℝ → Phase → Phase} {F G U : ℝ → Phase → ℝ}

/-- Scalar Grönwall inequality for the squared norm, allowing a
degenerate slab and derivatives only on the open interval. -/
theorem gronwall {y : ℝ → ℝ} {B M : ℝ} (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hy : ContinuousOn y (Icc a b)) (h0 : y a = 0)
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt y d t ∧ d ≤ B * y t + M)
    {t : ℝ} (ht : t ∈ Icc a b) : y t ≤ Real.exp (B * (b - a)) * M := by
  let z := fun r => Real.exp (-(B * (r - a))) * (y r + M)
  have hz : AntitoneOn z (Icc a b) := by
    have hc : ContinuousOn z (Icc a b) :=
      (show Continuous (fun r : ℝ => Real.exp (-(B * (r - a)))) by fun_prop).continuousOn.mul
        (hy.add continuousOn_const)
    have h (r : ℝ) (hr : r ∈ interior (Icc a b)) : ∃ d, HasDerivAt z d r ∧ d ≤ 0 := by
      rw [interior_Icc] at hr
      obtain ⟨d, hder, hle⟩ := hd r hr
      have hp := Real.exp_pos (-(B * (r - a)))
      have hle' : d - B * (y r + M) ≤ 0 := by
        linarith only [hle, mul_le_mul_of_nonneg_right hB hM]
      have he := (((hasDerivAt_id' r).sub_const a).const_mul B).fun_neg.exp
      refine ⟨_, he.mul (hder.add_const M), ?_⟩
      exact (show _ = Real.exp (-(B * (r - a))) * (d - B * (y r + M)) by ring).trans_le
        (mul_nonpos_of_nonneg_of_nonpos hp.le hle')
    exact antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
      (fun r hr => (h r hr).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun r hr => (h r hr).choose_spec.1.deriv.trans_le (h r hr).choose_spec.2)
  have h := hz ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [z, h0, sub_self, mul_zero, Real.exp_zero, zero_add, inv_one, one_mul, Real.exp_neg]
    at h
  have hB' := zero_le_one.trans hB
  rw [inv_mul_le_iff₀ (Real.exp_pos _)] at h
  exact ((le_add_of_nonneg_right hM).trans h).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hB')) hM)

/-- The spatial energy of the zero increment is zero at every order. -/
@[simp] theorem energySq_zero (Q : Set Phase) (m : ℕ) : energySq Q m 0 = 0 := by
  simp [energySq, energy, mixed]

/-- The forcing of a smooth slab problem has bounded Sobolev energies. -/
theorem bounded_energy (hQ : IsCompact Q) (hu : SpatiallySmooth a b U) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, energySq Q m (U t) ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (energySq_continuousOn m hQ hu)
  exact ⟨max M 0, le_max_right _ _, fun t ht =>
    (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))⟩

namespace Slab
variable (H : Slab a b K V F)
include H

/-- Uniform stability for arbitrary projected forcing.
The constant is independent of P, G, U and M. -/
theorem stability (hQ : IsCompact Q) (hK : K ⊆ interior Q) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Projector Q} {G U : ℝ → Phase → ℝ} {M : ℝ},
      P.Spectral → Slab a b K V G → GalerkinSolution P a b V G U → 0 ≤ M →
      (∀ t ∈ Icc a b, energySq Q m (G t) ≤ M) →
      ∀ t ∈ Icc a b, energySq Q m (U t) ≤ C * M := by
  obtain ⟨B, hB, h⟩ := H.differential_inequality hQ hK m
  refine ⟨_, Real.exp_pos (B * (b - a)), ?_⟩
  intro P G U M hP hG hU hM hF t ht
  refine gronwall hB hM (energySq_continuousOn _ hQ hU.regular)
    (by rw [hU.initial, energySq_zero]) ?_ ht
  intro r hr
  obtain ⟨d, hd, hle⟩ := h hP hG hU r hr
  exact ⟨d, hd, hle.trans (add_le_add le_rfl (hF _ (Ioo_subset_Icc_self hr)))⟩

/-- Uniform H^m control, for every m, simultaneously for all finite
spectral projections on the same box. -/
theorem uniform_energy (hQ : IsCompact Q) (hK : K ⊆ interior Q) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Projector Q} {U : ℝ → Phase → ℝ},
      P.Spectral → GalerkinSolution P a b V F U →
      ∀ t ∈ Icc a b, energySq Q m (U t) ≤ C := by
  obtain ⟨A, hA, h⟩ := H.stability hQ hK m
  obtain ⟨M, hM, hF⟩ := bounded_energy hQ H.forcing m
  exact ⟨A * M, mul_nonneg hA.le hM, fun hP hU => h hP H hU hM hF⟩

end Slab
end Landau.Galerkin
