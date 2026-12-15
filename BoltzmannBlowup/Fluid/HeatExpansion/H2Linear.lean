module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Space

/-!
# The linearised collision operator on phase L²

For §2 (`sec:regular`, `eq:approx`) the factor √M in the linearised term
belongs to velocity L² and is spatially constant. `linearData` applies
this velocity collision to each derivative component, with norm at most
two before multiplication by the factor −2 in the definition of 𝓛.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- The linear collision applied to a phase-space equivalence class. -/
def linearPhase (u : Lp ℝ 2 phaseVolume) : Lp ℝ 2 phaseVolume :=
  (phase_bound u).linear.memLp.toLp (linear u)

/-- The actual velocity integral is recovered almost everywhere. -/
theorem linearPhase_ae (u : Lp ℝ 2 phaseVolume) :
    linearPhase u =ᵐ[phaseVolume] linear u :=
  (phase_bound u).linear.memLp.coeFn_toLp

/-- The linear operator has norm at most two on phase L². -/
theorem linearPhase_bound (u : Lp ℝ 2 phaseVolume) : ‖linearPhase u‖^2 ≤ 4 * ‖u‖^2 := by
  rw [linearPhase,LerayEntropy.norm_square]
  exact (phase_bound u).linear.le

/-- Additivity in the phase-space equivalence classes. -/
theorem linearPhase_add (u w : Lp ℝ 2 phaseVolume) :
    linearPhase (u+w) = linearPhase u + linearPhase w := by
  have hu := Admissible.of_square (phase_bound u)
  have hw := Admissible.of_square (phase_bound w)
  apply Lp.ext
  refine (linearPhase_ae _).trans ?_
  exact ((Admissible.of_square (phase_bound _)).linear_congr (hu.add hw)
    (Lp.coeFn_add _ _)).trans ((hu.linear_add hw).trans
      (((linearPhase_ae u).symm.add (linearPhase_ae w).symm).trans (Lp.coeFn_add _ _).symm))

/-- Homogeneity in the phase-space equivalence classes. -/
theorem linearPhase_smul (c : ℝ) (u : Lp ℝ 2 phaseVolume) :
    linearPhase (c • u) = c • linearPhase u := by
  have hu := Admissible.of_square (phase_bound u)
  have hw : Admissible (c • (u : Phase → ℝ)) :=
    ⟨measurable_const.smul hu.measurable,hu.slices.mono fun _ hx => hx.const_smul c⟩
  apply Lp.ext
  refine (linearPhase_ae _).trans ?_
  refine ((Admissible.of_square (phase_bound _)).linear_congr hw (Lp.coeFn_smul _ _)).trans ?_
  rw [Admissible.linear_smul]
  filter_upwards [linearPhase_ae u,Lp.coeFn_smul c (linearPhase u)] with z hz hw
  simp only [hw,Pi.smul_apply,hz]

/-- Apply the velocity collision with √M to the full ambient derivative graph. -/
def linearData : Data →L[ℝ] Data :=
  LinearMap.mkContinuous
    { toFun := fun U => WithLp.toLp 2 fun l => linearPhase (U l)
      map_add' := fun _ _ => PiLp.ext fun _ => linearPhase_add _ _
      map_smul' := fun _ _ => PiLp.ext fun _ => linearPhase_smul _ _ }
    2 fun U => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
      norm_num only [show (2:ℝ)^2 = 4 by norm_num]
      exact Finset.sum_le_sum fun l _ => linearPhase_bound (U l)

/-- Identification of the ambient derivative operator on any L² representative. -/
theorem linearData_ae {f : Phase → ℝ} {U : Data} {l : Index}
    (hm : Measurable f) (he : U l =ᵐ[phaseVolume] f) :
    linearData U l =ᵐ[phaseVolume] linear f := by
  have hf := SquareBound.of_int hm ((Lp.memLp _).ae_eq he).integrable_sq
  exact (linearPhase_ae _).trans
    ((Admissible.of_square (phase_bound _)).linear_congr (Admissible.of_square hf) he)

end BoltzmannBlowup.Fluid.H2
