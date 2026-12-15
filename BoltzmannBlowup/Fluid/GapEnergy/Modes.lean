module

public import BoltzmannBlowup.Fluid.GapEnergy.Velocity

/-!
# Orthogonal projection and self-adjointness in velocity L²

In §2.1 (`sec:regular`), Π is the orthogonal projection onto the Gaussian
modes for mass, the three components of momentum, and energy. We identify
the concrete velocity integral with the Hilbert space projection, and
the linearised operator with a bounded symmetric positive operator whose
kernel is exactly that same subspace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

/-- One of the five Gaussian hydrodynamic modes as a velocity L² class. -/
def mode (i : Fin 5) : Velocity := (Spectral.basis_memLp i).toLp (Spectral.basis i)

/-- The subspace spanned by the Gaussian mass, momentum and energy modes. -/
def modes : Submodule ℝ Velocity := Submodule.span ℝ (range mode)

/-- The hydrodynamic subspace is finite dimensional and closed. -/
instance modes_finite : FiniteDimensional ℝ modes :=
  FiniteDimensional.span_of_finite ℝ (finite_range mode)

/-- The projected class has the usual expansion in the orthonormal modes. -/
theorem projection_sum (u : Velocity) :
    projection u = ∑ i, (∫ v, Spectral.basis i v * u v) • mode i := by
  let c := fun i => ∫ v, Spectral.basis i v * u v
  have hm (i : Fin 5) : (c i • mode i : Velocity) =ᵐ[volume]
      (fun v => c i * Spectral.basis i v) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    exact ((Spectral.basis_memLp i).coeFn_toLp).mono fun _ h => congrArg (c i * ·) h
  refine Lp.ext (((Spectral.P_memLp u).coeFn_toLp).trans ?_)
  refine EventuallyEq.symm ((Lp.coeFn_finsetSum _ _).trans ?_)
  filter_upwards [ae_all_iff.mpr hm] with v hv
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hv i

/-- The integral projection is the Hilbert-space orthogonal projection Π. -/
theorem projection_eq (u : Velocity) : projection u = modes.starProjection u := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ (fun w hw => ?_)
  · rw [projection_sum]
    exact modes.sum_mem (fun i _ => modes.smul_mem _ (Submodule.subset_span (mem_range_self i)))
  · refine Submodule.span_induction (p := fun w _ => ⟪u - projection u,w⟫ = 0)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i,rfl⟩
      have he := LerayEntropy.pairing (Spectral.basis_memLp i) (Lp.memLp u)
      rw [Lp.toLp_coeFn] at he
      rw [real_inner_comm,inner_sub_right,mode,projection,he,
        LerayEntropy.pairing,Spectral.basis_mul_P,sub_self]
    · exact inner_zero_right _
    · intro x y _ _ hx hy
      rw [inner_add_right,hx,hy,add_zero]
    · intro a x _ hx
      rw [real_inner_smul_right,hx,mul_zero]

/-- Exact bilinear identity on velocity equivalence classes. -/
theorem operator_pair (u v : Velocity) :
    ⟪operator u,v⟫ =
      (∫ p, Spectral.jump v p * Spectral.jump u p ∂collisionVolume) / 4 := by
  have h := LerayEntropy.pairing (Lp.memLp v) (L_square (velocity_square u)).memLp
  rw [Lp.toLp_coeFn] at h
  rw [real_inner_comm,operator,h,velocity_pair (velocity_square u) (Lp.memLp v)]

/-- Symmetry of the linearised operator in the square-root variables. -/
theorem operator_symm (u v : Velocity) : ⟪operator u,v⟫ = ⟪u,operator v⟫ := by
  rw [operator_pair,real_inner_comm (operator v),operator_pair]
  simp_rw [mul_comm (Spectral.jump u _)]

/-- The linearised operator has norm at most four. -/
theorem operator_norm (u : Velocity) : ‖operator u‖ ≤ 4 * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [operator,LerayEntropy.norm_square,mul_pow,show (4:ℝ)^2 = 16 by norm_num]
  exact (L_square (velocity_square u)).le

/-- The continuous linear operator on velocity L², with the normalization
𝓛 = −2Γ(√M,·). Symmetry gives linearity of the representatives. -/
def linearised : Velocity →L[ℝ] Velocity :=
  LinearMap.mkContinuous
    { toFun := operator
      map_add' := by
        intro u v
        refine ext_inner_right ℝ fun w => ?_
        rw [operator_symm,inner_add_left,inner_add_left,operator_symm,operator_symm]
      map_smul' := by
        intro a u
        refine ext_inner_right ℝ fun w => ?_
        simp only [RingHom.id_apply]
        rw [operator_symm,real_inner_smul_left,real_inner_smul_left,operator_symm] }
    4 operator_norm

/-- The form of 𝓛 is nonnegative. -/
theorem linearised_nonneg (u : Velocity) : 0 ≤ ⟪linearised u,u⟫ := by
  obtain ⟨_,hc,h⟩ := inner_gap
  exact (mul_nonneg hc.le (sq_nonneg _)).trans (h u)

/-- Precisely the macroscopic modes are killed by 𝓛. -/
theorem linearised_zero_iff (u : Velocity) : linearised u = 0 ↔ u ∈ modes := by
  rw [← modes.starProjection_eq_self_iff,← projection_eq]
  constructor
  · intro h
    obtain ⟨_,hc,hgap⟩ := inner_gap
    have hz := hgap u
    change operator u = 0 at h
    rw [h,inner_zero_left] at hz
    have hn : ‖u - projection u‖ = 0 := by
      by_contra hn
      exact hz.not_gt (mul_pos hc (sq_pos_of_ne_zero hn))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  · intro h
    have he : (u : Vel → ℝ) =ᵐ[volume] Spectral.P u := by
      have ha : (projection u : Vel → ℝ) =ᵐ[volume] Spectral.P u :=
        (Spectral.P_memLp u).coeFn_toLp
      rwa [h] at ha
    change operator u = 0
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    rw [operator_pair]
    have hv := LerayEntropy.jump_ae he
    rw [integral_congr_ae (g := fun _ => (0:ℝ)) (hv.mono fun p hp => by
      simp [hp,Spectral.jump_P]),integral_zero,zero_div]

/-- The spectral gap in Hilbert-space notation using the orthogonal projection. -/
theorem spectral_gap :
    ∃ c > (0:ℝ), ∀ u : Velocity, c * ‖u - modes.starProjection u‖^2 ≤ ⟪linearised u,u⟫ := by
  obtain ⟨c,hc,h⟩ := inner_gap
  exact ⟨c,hc,fun u => by rw [← projection_eq]; exact h u⟩

end BoltzmannBlowup.Fluid.GapEnergy
