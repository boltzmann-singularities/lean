module

public import BoltzmannBlowup.Fluid.Moments.Propagation
public import BoltzmannBlowup.Fluid.Regular.Gamma

/-!
# The regular gas and the homogeneous reference

These estimates put the regular family and the Maxwellian in the
spaces used to prove `eq:integrated`. In particular, the equation for
the background holds in the same mild form, including both endpoints,
as the equation for the perturbed solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open BoltzmannBlowup.Fluid.Regular

variable {ε T U V A B C a : ℝ} {F : Gas} {G : ℝ → Gas}

/-- The Maxwellian product is conserved for every deflection angle. -/
theorem maxwell_pair (v : Vel) (p : CollisionSpace) :
    QplusTerm M M v p = M v * M p.1 := by
  unfold QplusTerm
  simp only [← sqrtM_sq, ← mul_pow, sqrtM_pair]

/-- The full collision operator annihilates the Maxwellian. -/
theorem collision_equilibrium : collision equilibrium equilibrium = 0 := by
  funext x v
  change Q M M v = 0
  rw [Mild.Q_self]
  simp only [Qplus, maxwell_pair, integral_const_mul, mass]
  have he : (∫ a : CollisionSpace, M a.1 ∂collisionMeasure) = ∫ v, M v :=
    Energy.preserved_integral (measurePreserving_fst (ν := scattering)) continuous_M.measurable
  rw [he]
  exact sub_self _

/-- Finiteness of the Maxwellian second moment. -/
theorem equilibrium_moment : VBound 2 M (moment 2 M) := by
  refine ⟨continuous_M.measurable, ?_, le_rfl⟩
  unfold vWeight
  simp only [Real.rpow_ofNat, bracket_sq, abs_of_pos (M_pos _), add_mul, one_mul]
  exact integrable_M.add (integrable_norm_pow_mul_M 2)

/-- Finiteness of the second moment of the square root Maxwellian. -/
theorem sqrt_moment : VBound 2 sqrtM (moment 2 sqrtM) := by
  refine ⟨continuous_sqrtM.measurable, ?_, le_rfl⟩
  unfold vWeight
  simp only [Real.rpow_ofNat, bracket_sq, abs_of_pos (sqrtM_pos _), add_mul, one_mul]
  exact integrable_sqrtM.add (integrable_norm_pow_mul_sqrtM 2)

/-- The reference phase density is measurable. -/
theorem equilibrium_meas : Measurable (Function.uncurry equilibrium) :=
  continuous_M.measurable.comp measurable_snd

/-- Uniform local second moment throughout the regular family. -/
theorem regular_moment (hG : RegularFamily ε V G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 V, ∀ x, VBound 2 (G a t x) B := by
  obtain ⟨c,K,_,_,h⟩ := hG.gaussian
  exact ⟨_, (sqrt_moment.scale K).nonneg, fun a ha t ht x =>
    (sqrt_moment.scale K).mono (slice_meas (hG.phase a ha t ht).continuous.measurable x)
      le_rfl (fun v => by rw [abs_of_pos (hG.positive a ha t ht x v)]
                          exact (h a ha t ht x v).2.trans (le_abs_self _))⟩

/-- A bounded weighted solution remains in every larger weighted ball. -/
theorem solution_widen (hF : Mild.Solution ε T U A F) (hAB : A ≤ B) :
    Mild.Solution ε T U B F :=
  ⟨hF.continuous, (hF.weighted.enlarge hAB).bound, hF.integrable, hF.mild, hF.flow⟩

/-- The regular family obeys the weighted envelope on a subinterval. -/
theorem regular_weighted (T : ℝ) (hUV : U ≤ V) (hG : RegularFamily ε V G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ parameters ε, Mild.Weighted ε T U B (G a) := by
  obtain ⟨K,hK,h⟩ := hG.velocity 0 5
  refine ⟨K,hK, fun a ha => ⟨?_,?_⟩⟩
  · exact (hG.smooth a ha).continuousOn.mono
      (Set.prod_mono (Icc_subset_Icc le_rfl hUV) Subset.rfl)
  · intro t ht x v
    have he : |G a t x v| ≤ K * bracket v ^ (-(5 : ℝ)) := by
      rw [Real.rpow_neg (bracket_pos _).le, Real.rpow_ofNat,
        le_mul_inv_iff₀ (pow_pos (bracket_pos v) _), mul_comm]
      simpa using h a ha t (Icc_subset_Icc le_rfl hUV ht) (x,v)
    exact he.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le (bracket_one v)
        (show -(5:ℝ) ≤ -9/2 by norm_num)).trans (Gain.power_le_envelope ε T t x v)) hK)

/-- Pass from regular transport derivatives to the mild equation. -/
theorem regular_solution (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T + 1)
    (hUV : U ≤ V) (hG : RegularFamily ε V G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ parameters ε, Mild.Solution ε T U B (G a) := by
  obtain ⟨C,hK⟩ := Mild.kernel_bounds hε hT hU
  obtain ⟨B,hB,hW⟩ := regular_weighted T hUV hG
  refine ⟨B,hB, fun a ha => ?_⟩
  have h := hW a ha
  have hi := (hK.signed_source hε hB h).integrable ε
  have hd (t : ℝ) (ht : t ∈ Icc 0 U) (y v : Vel) :
      HasDerivWithinAt (fun s => G a s (freeX ε s y v) v)
        (Mild.signed ε (G a) t (freeX ε t y v) v) (Icc 0 U) t :=
    (hG.flow a ha t (Icc_subset_Icc le_rfl hUV ht) y v).mono (Icc_subset_Icc le_rfl hUV)
  refine ⟨h.joint, h.bound, hi, ?_, fun t ht _ => hd t ht⟩
  intro t ht y v
  have he := Mild.recover_integral hT (h.joint.line ε y v) (hi y v)
    (fun s hs => hd s hs.1 y v) t ht
  rw [Mild.freeX_zero] at he
  exact he

/-- A common weighted ball for comparing a mild solution and any
regular background. -/
theorem comparison_exists (hε : 0 < ε) (hT : 0 ≤ T) (h₀ : 0 ≤ U) (hU : U ≤ T + 1)
    (hUV : U ≤ V) (hG : RegularFamily ε V G) (ha : a ∈ parameters ε)
    (hA : 0 ≤ A) (hF : Mild.Solution ε T U A F) :
    ∃ A B C, Comparison ε T U A B C F (G a) := by
  obtain ⟨C,hK⟩ := Mild.kernel_bounds hε hT hU
  obtain ⟨R,hR,hS⟩ := regular_solution hε hT hU hUV hG
  obtain ⟨B,hB,hv⟩ := regular_moment hG
  exact ⟨A+R,B,C,hε,hT,h₀,add_nonneg hA hR,hB,hK,
    solution_widen hF (le_add_of_nonneg_right hR),
    solution_widen (hS a ha) (le_add_of_nonneg_left hA),
    fun t ht => hv a ha t (Icc_subset_Icc le_rfl hUV ht)⟩

end BoltzmannBlowup.Fluid.Moments
