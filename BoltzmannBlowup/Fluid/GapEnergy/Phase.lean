module

public import BoltzmannBlowup.Fluid.GapEnergy.Velocity
public import BoltzmannBlowup.Fluid.Energy.Phase

/-!
# Macroscopic projection over the velocity fibres

For the estimate in §2.2 (`sec:regular`), project at fixed position.
`micro_square` and `Gap.phase` give the L² projection bound and the
integrated coercivity inequality. `pair_micro` eliminates the
macroscopic part from the scalar product against any microscopic source.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

/-- Projection onto the five Maxwellian modes at fixed position. -/
def project (f : Phase → ℝ) (z : Phase) : ℝ := Spectral.P (atX f z.1) z.2

/-- Complementary projection on phase space. -/
def micro (f : Phase → ℝ) (z : Phase) : ℝ := f z - project f z

variable {f g : Phase → ℝ} {A B c : ℝ}

/-- Joint measurability of a velocity projection. -/
theorem project_measurable (hf : Measurable f) : Measurable (project f) := by
  have hm (i : Fin 5) : Measurable (fun x : Vel => ∫ v, Spectral.basis i v * atX f x v) :=
    (((Spectral.basis_continuous i).measurable.comp measurable_snd).mul hf).stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  unfold project Spectral.P
  refine Finset.measurable_fun_sum Finset.univ fun i _ => ?_
  exact
    ((hm i).comp (measurable_fst (β := Vel))).mul ((Spectral.basis_continuous i).measurable.comp measurable_snd)

/-- Macroscopic projection contracts the phase L² norm. -/
theorem project_square (hf : SquareBound phaseVolume f A) :
    SquareBound phaseVolume (project f) A := by
  refine square_of_slices (project_measurable hf.meas) hf.slice_int ?_ hf.slice_le
  filter_upwards [hf.atX_ae] with x hx
  exact ⟨(Spectral.P_continuous (atX f x)).measurable, (Spectral.P_memLp (atX f x)).integrable_sq,
    Spectral.P_contraction hx.memLp⟩

/-- Microscopic projection also contracts the phase L² norm. -/
theorem micro_square (hf : SquareBound phaseVolume f A) :
    SquareBound phaseVolume (micro f) A := by
  refine square_of_slices (hf.meas.sub (project_measurable hf.meas)) hf.slice_int ?_ hf.slice_le
  filter_upwards [hf.atX_ae] with x hx
  change SquareBound volume (fun v => atX f x v - Spectral.P (atX f x) v) (sliceEnergy f x)
  exact ⟨hx.meas.sub (Spectral.P_continuous (atX f x)).measurable,
    (hx.memLp.sub (Spectral.P_memLp (atX f x))).integrable_sq,
    (le_add_of_nonneg_right (integral_nonneg fun v => sq_nonneg (Spectral.P (atX f x) v))).trans_eq
      (Spectral.P_pythagoras hx.memLp)⟩

/-- Tested velocity gap in phase space. The operator `Energy.linear`
uses Γ(√M,·), so the factor −2 is displayed explicitly. -/
theorem Gap.phase (hc : Gap c) (hf : SquareBound phaseVolume f A) :
    c * (∫ z, micro f z ^ 2 ∂phaseVolume) ≤ -2 * (∫ z, f z * linear f z ∂phaseVolume) := by
  have hm := (micro_square hf).int
  have hl := hf.mul hf.linear
  rw [integral_prod _ hm,integral_prod _ hl,← integral_const_mul,← integral_const_mul (-2:ℝ)]
  refine integral_mono_ae (hm.integral_prod_left.const_mul c)
    (hl.integral_prod_left.const_mul (-2:ℝ)) ?_
  filter_upwards [hf.atX_ae] with x hx
  have h := hc hx
  simp_rw [L,mul_left_comm (atX f x _) (-2:ℝ),integral_const_mul] at h
  exact h

/-- The projected part gives no contribution against a source with
zero hydrodynamic projection. -/
theorem pair_project (hf : SquareBound phaseVolume f A) (hg : SquareBound phaseVolume g B)
    (ho : ∀ x, Spectral.P (atX g x) = 0) :
    (∫ z, project f z * g z ∂phaseVolume) = 0 := by
  rw [integral_prod _ ((project_square hf).mul hg)]
  refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [hg.atX_ae] with x hx
  change (∫ v, Spectral.P (atX f x) v * atX g x v) = 0
  rw [Spectral.integral_P_mul (atX f x) hx.memLp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Spectral.basis_mul_P (atX g x) i,ho]
  simp

/-- Pairing with a microscopic source only involves the microscopic error. -/
theorem pair_micro (hf : SquareBound phaseVolume f A) (hg : SquareBound phaseVolume g B)
    (ho : ∀ x, Spectral.P (atX g x) = 0) :
    (∫ z, f z * g z ∂phaseVolume) = ∫ z, micro f z * g z ∂phaseVolume := by
  simp only [micro,sub_mul]
  rw [integral_sub (hf.mul hg) ((project_square hf).mul hg),pair_project hf hg ho,sub_zero]

end BoltzmannBlowup.Fluid.GapEnergy
