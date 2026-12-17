module

public import BoltzmannSoft.Regularity.Partial
public import BoltzmannSoft.Regularity.Tame

/-!
# Time differentiation at displaced phase points

For §2.4, after `eq:product` (2.8), differentiating a collision
input in time also differentiates its displacement in the characteristic
coordinates. Theorem `time_shift` computes the derivative, and
`time_coefficients` separates the displacement into a finite sum of
fixed directions with polynomially bounded coefficients.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannSoft.Regular

/-- Chain rule along the phase displacement of a collision input. -/
theorem time_shift {T : ℝ} {U : Field} {D : ℝ × Phase → (ℝ × Phase) →L[ℝ] ℝ}
    (hd : ∀ t ∈ Ioo 0 T, ∀ z : Phase,
      HasFDerivAt (fun q : ℝ × Phase => U q.1 q.2) (D (t,z)) (t,z))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (z : Phase) (b : Vel) :
    HasDerivAt (fun u => U u (shift u z b)) (D (t, shift t z b) (1, -b, 0)) t := by
  have hb : HasDerivAt (fun u : ℝ => -u • b) (-b) t := by
    simpa only [Pi.neg_apply,neg_smul,one_smul] using (hasDerivAt_id' t).neg.smul_const b
  have hs : HasDerivAt (fun u => shift u z b) (-b,0) t :=
    (hb.prodMk (hasDerivAt_const t b)).const_add z
  exact (hd t ht (shift t z b)).comp_hasDerivAt t
    (f := fun u => (u,shift u z b)) ((hasDerivAt_id' t).prodMk hs)

/-- The time tangent of each displaced input is a finite linear
combination of fixed directions with coefficients of at most linear growth. -/
theorem time_coefficients (b : CollisionSpace → Vel) (hb : Continuous b)
    (hB : ∀ p, ‖b p‖ ≤ ‖p.1‖) :
    ∃ n : ℕ, ∃ c : Fin n → CollisionSpace → ℝ, (∀ i, Coefficient (c i)) ∧
      ∃ v : Fin n → ℝ × Phase, ∀ p : CollisionSpace,
        ((1, -(b p), 0) : ℝ × Phase) = ∑ i, c i p • v i := by
  let e := Module.finBasis ℝ (ℝ × Phase)
  let L := fun i => LinearMap.toContinuousLinearMap (e.coord i)
  let a : CollisionSpace → ℝ × Phase := fun p => (1,-b p,0)
  have ha : Continuous a := by unfold a; fun_prop
  refine ⟨_,fun i p => L i (a p),fun i => ?_,e,fun p => (e.sum_repr (a p)).symm⟩
  refine ⟨((L i).continuous.comp ha).measurable, ‖L i‖,norm_nonneg _,1,fun p => ?_⟩
  rw [← Real.norm_eq_abs,pow_one]
  refine ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simp only [a,Prod.norm_def,norm_neg,norm_one,norm_zero,max_le_iff]
  exact ⟨le_add_of_nonneg_right (norm_nonneg _),
    (hB p).trans (le_add_of_nonneg_left zero_le_one),by positivity⟩

end BoltzmannSoft.Regular
