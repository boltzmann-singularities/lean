module

public import BoltzmannBlowup.Fluid.UniformPerturb.Critical

/-!
# Stability of the refined derivative profiles under transport and translations

For the finite differences in `eq:control`, the two broad weights are
comparable at positions at most one unit apart. No shift estimate for
the narrow profile will be required in the collision integrals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}


namespace Fast

variable {K P L t : ℝ} {x y v : Vel}

/-- A unit perturbation of the position costs at most a factor two. -/
theorem decay_shift {μ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (hxy : ‖x-y‖ ≤ 1) :
    bracket x ^ (-μ) ≤ 2 * bracket y ^ (-μ) := by
  have hc : bracket y ≤ 2 * bracket x := by
    linarith only [bracket_triangle y x, hxy, bracket_one x]
  refine (decay_compare (bracket_pos y) (bracket_pos x) zero_lt_two hμ hc).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (bracket_pos _).le _)
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hμ'

/-- Apply the same spatial estimate after rescaling by the velocity. -/
theorem broad_shift {μ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (hxy : ‖x-y‖ ≤ 1)
    (m : ℝ) (v : Vel) : broad m μ x v ≤ 2 * broad m μ y v := by
  have hs : ‖(bracket v)⁻¹ • x - (bracket v)⁻¹ • y‖ ≤ 1 := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (bracket_pos _)).le]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (bracket_pos _).le) hxy).trans
      (inv_le_one_of_one_le₀ (bracket_one _))
  rw [broad,broad,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (decay_shift hμ hμ' hs) (Real.rpow_nonneg (bracket_pos _).le _)

/-- Move both broad profiles to the same centre. -/
theorem tails_shift (hxy : ‖x-y‖ ≤ 1) (v : Vel) : tails x v ≤ 2 * tails y v := by
  rw [tails,tails,mul_add]
  exact add_le_add (broad_shift zero_le_one le_rfl hxy ..)
    (broad_shift transportB_pos.le transportB_lt_one.le hxy ..)

/-- One factor controls the two broad profiles along every flight of
the slab and is independent of the balancing coefficient K. -/
theorem localWeight_flight (hε : 0 < ε) (hU : 0 ≤ U) (T : ℝ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {K}, 0 ≤ K → FlightWeight ε U P (localWeight ε T K) := by
  let P := 1 + U/ε
  have hP : 1 ≤ P := le_add_of_nonneg_right (by positivity)
  refine ⟨P,hP,fun {_} hK => ⟨zero_lt_one.trans_le hP,fun _ _ _ _ =>
    (localWeight_pos hK ..).le,?_⟩⟩
  intro t ht s hs x v
  have hu : |(s-t)/ε| ≤ U/ε := by
    rw [abs_div,abs_of_pos hε,abs_of_nonpos (sub_nonpos.mpr hs.2)]
    exact div_le_div_of_nonneg_right (by linarith only [hs.1,ht.2]) hε.le
  have hc : critical (freeX ε (s-t) x v) v ≤ P * critical x v := by
    simpa only [critical,Real.rpow_one] using
      broad_flight zero_le_one hu (3+transportB) x v
  have hb := (broad_flight transportB_pos.le hu (9/2) x v).trans
    (mul_le_mul_of_nonneg_right
      (show P ^ transportB ≤ P by simpa using
        Real.rpow_le_rpow_of_exponent_le hP transportB_lt_one.le) (broad_pos ..).le)
  unfold localWeight tails
  rw [narrow_flight,mul_add P,mul_left_comm P _ (_ + _),mul_add P]
  exact add_le_add (le_mul_of_one_le_left (narrow_pos ..).le hP)
    (mul_le_mul_of_nonneg_left (add_le_add hc hb) hK)

/-- For the difference at two positions, use the sum of the two weights. -/
def summed (W : Gas) (z : Vel) : Gas := fun t x v => W t x v + W t (x+z) v

/-- The comparison factor is unchanged for this sum. -/
theorem summed_flight {W : Gas} (hW : FlightWeight ε U P W) (z : Vel) :
    FlightWeight ε U P (summed W z) := by
  refine ⟨hW.const_pos,fun _ ht _ _ => add_nonneg (hW.nonneg _ ht ..) (hW.nonneg _ ht ..),?_⟩
  intro t ht s hs x v
  rw [summed,summed,mul_add,show freeX ε (s-t) x v + z = freeX ε (s-t) (x+z) v by
    rw [freeX,freeX,add_right_comm]]
  exact add_le_add (hW.compare t ht s hs x v) (hW.compare t ht s hs (x+z) v)

/-- The undifferentiated narrow term is smaller than the new narrow term. -/
theorem narrow_p_le_q (ε T t : ℝ) (x v : Vel) :
    narrow ε T decayP t x v ≤ narrow ε T decayQ t x v :=
  mul_le_mul_of_nonneg_right (decay_mono (by norm_num [decayQ,decayP]) v)
    (Real.rpow_nonneg (bracket_pos _).le _)

/-- Multiplication by the spatial mass factor offsets the unweighted
broad term of the solution envelope. -/
theorem envelope_spatial (hK : 1 ≤ K) (ε T t : ℝ) (x v : Vel) :
    envelope ε T t x v * bracket x ^ (-transportB) ≤ localWeight ε T K t x v := by
  rw [envelope,add_mul,localWeight]
  refine add_le_add ((mul_le_of_le_one_right (narrow_pos ..).le
    (decay_le_one transportB_pos.le x)).trans (narrow_p_le_q ..)) ?_
  refine le_trans ?_ (le_mul_of_one_le_left (tails_pos ..).le hK)
  refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ critical x v from (broad_pos ..).le))
  rw [broad,neg_div]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (bracket_pos v).le _)
  refine Real.rpow_le_rpow_of_nonpos (bracket_pos _) (bracket_mono ?_) (neg_nonpos.mpr
    transportB_pos.le)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (bracket_pos _)).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (bracket_one _))

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
