module

public import BoltzmannBlowup.Fluid.Statement

/-!
# Return to the unscaled collision equation

For the solutions in `sec:conclude` the change of variables after
`eq:BE` returns the collision rate and characteristic speed to one.
This also preserves bounds and local rapid decay of the initial data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

/-- The gas in units of the Knudsen length and its squared time scale. -/
def toUnit (ε : ℝ) (F : Gas) : Gas :=
  fun t x => F (ε^2 * t) (ε • x)

variable {ε T : ℝ} {F : Gas}

private def dilation (ε : ℝ) : Phase →L[ℝ] Phase :=
  (ε • ContinuousLinearMap.id ℝ Vel).prodMap (ContinuousLinearMap.id ℝ Vel)

private theorem unit_initial (ε : ℝ) (F : Gas) :
    Function.uncurry (toUnit ε F 0) = Function.uncurry (F 0) ∘ dilation ε := by
  funext z
  change F (ε^2 * 0) (ε • z.1) z.2 = F 0 (ε • z.1) z.2
  rw [mul_zero]

private theorem unit_initial_bound (hf : Initial F) (ε : ℝ) (m : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ m (Function.uncurry (toUnit ε F 0)) z‖ ≤
    ‖iteratedFDeriv ℝ m (Function.uncurry (F 0)) (dilation ε z)‖ * ‖dilation ε‖^m := by
  rw [unit_initial,(dilation ε).iteratedFDeriv_comp_right hf.smooth z (by simp)]
  simpa using (iteratedFDeriv ℝ m (Function.uncurry (F 0)) (dilation ε z)
    ).norm_compContinuousLinearMap_le (E := fun _ => Phase) (fun _ => dilation ε)

/-- The initial bounds survive the change of units, with constants allowed
to depend on the fixed scale. -/
theorem Initial.unscaled (hf : Initial F) (ε : ℝ) : Initial (toUnit ε F) := by
  refine ⟨fun x v => ?_,?_,?_,?_⟩
  · simpa only [toUnit,mul_zero] using hf.positive (ε • x) v
  · rw [unit_initial]
    exact hf.smooth.comp (dilation ε).contDiff
  · intro m hm
    obtain ⟨C,hC⟩ := hf.bounded m hm
    exact ⟨C * ‖dilation ε‖^m,fun z => (unit_initial_bound hf ε m z).trans
      (mul_le_mul_of_nonneg_right (hC _) (by positivity))⟩
  · intro m k R
    obtain ⟨C,hC⟩ := hf.rapid m k (‖ε‖ * R)
    refine ⟨C * ‖dilation ε‖^m,fun x v hx => ?_⟩
    have he : ‖ε • x‖ ≤ ‖ε‖ * R := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (unit_initial_bound hf ε m (x,v))
      (pow_nonneg (bracket_pos v).le k)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC _ v he) (by positivity)

private theorem unit_time (he : 0 < ε) (T : ℝ) :
    MapsTo (fun t => ε^2 * t) (Ico 0 (T / ε^2)) (Ico 0 T) := by
  intro t ht
  exact ⟨mul_nonneg (sq_nonneg ε) ht.1,(mul_comm _ _).trans_lt
    ((lt_div_iff₀ (pow_pos he 2)).mp ht.2)⟩

private theorem unit_space (he : 0 < ε) (s : ℝ) (y v : Vel) :
    freeX ε (ε^2 * s) (ε • y) v = ε • freeX 1 s y v := by
  rw [freeX,freeX,div_one,smul_add,smul_smul]
  congr 2
  field_simp

/-- Solutions at fixed positive Knudsen number solve the unscaled equation
after the time and space dilation, including at the initial time. -/
theorem ClassicalSolution.unscaled (hf : ClassicalSolution ε T F) (he : 0 < ε) :
    ClassicalSolution 1 (T / ε^2) (toUnit ε F) := by
  obtain ⟨C,hC⟩ := hf.bounded
  have ht := unit_time he T
  refine ⟨⟨C,fun t h x => hC _ (ht h) (ε • x)⟩,
    fun t h x => hf.positive _ (ht h) (ε • x),?_,
    fun t h => (hf.smooth _ (ht h)).comp (dilation ε).contDiff,
    fun t h x => hf.collision _ (ht h) (ε • x),?_⟩
  · exact hf.joint.comp (f := fun z : ℝ × Phase => (ε^2 * z.1,ε • z.2.1,z.2.2))
      (by fun_prop) (fun _ h => ⟨ht h.1,mem_univ _⟩)
  · intro t h y v
    have d : HasDerivAt (fun s => ε^2 * s) (ε^2) t := by
      simpa using (hasDerivAt_id' t).const_mul (ε^2)
    have h₀ := (hf.equation _ (ht h) (ε • y) v).comp t d.hasDerivWithinAt ht
    simp only [Function.comp_def,unit_space he] at h₀
    simp only [toUnit,one_pow,inv_one,one_mul]
    rwa [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 he.ne'),one_mul] at h₀

/-- A comparison solution still passes smoothly through the rescaled focus. -/
theorem SmoothThrough.unscaled (hf : SmoothThrough ε T F) (he : 0 < ε) :
    SmoothThrough 1 (T / ε^2) (toUnit ε F) := by
  obtain ⟨U,hU,hg,hs⟩ := hf
  refine ⟨U / ε^2,div_lt_div_of_pos_right hU (pow_pos he 2),hg.unscaled he,?_⟩
  refine hs.comp (f := fun z : ℝ × Phase => (ε^2 * z.1,ε • z.2.1,z.2.2)) (by fun_prop)
    (fun z h => ⟨⟨mul_nonneg (sq_nonneg ε) h.1.1,?_⟩,mem_univ _⟩)
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (pow_pos he 2)).mp h.1.2)

end BoltzmannBlowup.Fluid
