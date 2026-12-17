module

public import Boltzmann.Construction.Uniform
public import Boltzmann.Limit.Bounds

/-!
# From uniform bounds to the hypotheses of the compactness argument

At the start of §5, (4.6) `eq:uniform` supplies the bounds needed in
`PhaseBounds` and `TransportBounds`. The origin characteristic gives a common
integrable bound for all velocities in a fixed ball. Differentiating the
time-dependent coefficients of phase derivatives only costs a bound for the words
themselves.

Main declarations
* `UniformWords.phaseBounds`
* `UniformWords.transportBounds`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Geometry Set MeasureTheory Filter
open scoped Topology

variable {p η ε R : ℝ} {F G : ℕ → Gas}

/-- Comparison with the characteristic through the origin. -/
theorem E_origin_bound (hη₀ : 0 ≤ η) (hη : η < 1) (t : ℝ) (x v : Vel) :
    E η t x v ≤ bracket v * E η t 0 0 := by
  have hV := bracket_pos v
  have hX := Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket x)
    (show η - 2 ≤ 0 by linarith)
  have hP : P η (|1 - t| * bracket v) ≤ P η |1 - t| := by
    have h := abs_nonneg (1 - t)
    have hx := le_mul_of_one_le_right h (one_le_bracket v)
    unfold P
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · rw [Real.mul_rpow h hV.le]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (neg_nonpos.mpr hη₀))
    · exact pow_le_pow_left₀ (by positivity)
        (add_le_add_right (Real.rpow_le_rpow h hx (sub_nonneg.mpr hη.le)) _) 2
  have hbr : bracket (0 : Vel) = 1 := by simp [bracket]
  simp only [E, hbr, Real.one_rpow, one_mul, mul_one, mul_add]
  exact add_le_add (add_le_add (add_le_add (one_le_bracket v)
    (mul_le_of_le_one_right hV.le hX))
    (le_mul_of_one_le_left (P_nonneg η (abs_nonneg _)) (one_le_bracket v)))
    (mul_le_mul_of_nonneg_left hP hV.le)

/-- On a bounded velocity set the singular weight admits one integrable
majorant, independent of the spatial coordinate. -/
theorem E_local_majorant (hη₀ : 0 ≤ η) (hη : η < 1) (R : ℝ) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 2) ∧
      ∀ (t : ℝ) (x v : Vel), ‖v‖ ≤ R → E η t x v ≤ M t := by
  refine ⟨fun t => (1 + R) * E η t 0 0, ?_, fun t x v hv => ?_⟩
  · rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [smul_zero, add_zero] using (E_line_integrable hη₀ hη 0 0).const_mul (1 + R)
  · have hbr : bracket v ≤ 1 + ‖v‖ := by
      have h₀ : bracket (0 : Vel) = 1 := by simp [bracket]
      simpa only [zero_add, h₀] using Geometry.bracket_add 0 v
    exact (E_origin_bound hη₀ hη t x v).trans (mul_le_mul_of_nonneg_right
      (hbr.trans (add_le_add_right hv _)) (zero_le_one.trans (one_le_E _ _ _ _)))

/-- Scalar phase components are continuous along characteristics. -/
theorem WordCombination.continuous (h : UniformWords p η (fun _ => ε) F)
    (hg : WordCombination F G) (n : ℕ) (y v : Vel) :
    ContinuousOn (fun t => G n t (y + t • v) v) (Icc 0 2) := by
  induction hg with
  | ofWord I => exact h.continuous I n y v
  | sub _ _ ihg ihh => exact ihg.sub ihh
  | timeMul _ ih => exact continuousOn_id.mul ih
  | congr _ e ih =>
    refine ih.congr ?_
    intro t ht
    simp only [e n t ht]

/-- The coefficient derivative terms are harmless because E ≥ 1.
The regularisation index does not enter the constant. -/
theorem WordCombination.transport (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (h : UniformWords p η (fun _ => ε) F) (hg : WordCombination F G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (y v : Vel), ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 →
      DifferentiableAt ℝ (fun r => G n r (y + r • v) v) t ∧
      |alongDerivative (G n) t y v| ≤ C * E η t (y + t • v) v := by
  induction hg with
  | ofWord I =>
    obtain ⟨C, hC, hd⟩ := h.transport I
    refine ⟨C * ε ^ 2, by positivity, fun n y v t ht ht' => ?_⟩
    obtain ⟨hd, hb⟩ := hd n t ht ht' y v
    exact ⟨hd, hb.trans (mul_le_of_le_one_right
      (mul_nonneg (by positivity) (zero_le_one.trans (one_le_E _ _ _ _))) (W_le_one hp _ _ _))⟩
  | sub _ _ ihg ihh =>
    obtain ⟨C, hC, hg⟩ := ihg
    obtain ⟨D, hD, hh⟩ := ihh
    refine ⟨C + D, by positivity, fun n y v t ht ht' => ?_⟩
    obtain ⟨hd, hb⟩ := hg n y v t ht ht'
    obtain ⟨hd', hb'⟩ := hh n y v t ht ht'
    have H := hd.hasDerivAt.sub hd'.hasDerivAt
    refine ⟨H.differentiableAt, ?_⟩
    unfold alongDerivative
    refine (congrArg abs H.deriv).trans_le ?_
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add hb hb')
  | timeMul hg ih =>
    obtain ⟨C, hC, hd⟩ := ih
    obtain ⟨D, hD, hb⟩ := hg.envelope h.words
    refine ⟨D * ε + 2 * C, by positivity, fun n y v t ht ht' => ?_⟩
    obtain ⟨hd, hdt⟩ := hd n y v t ht ht'
    have H := (hasDerivAt_id' t).mul hd.hasDerivAt
    refine ⟨H.differentiableAt, ?_⟩
    unfold alongDerivative
    refine (congrArg abs H.deriv).trans_le ?_
    rw [one_mul, add_mul, mul_assoc 2]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (hb n t (Ioo_subset_Icc_self ht) (y + t • v) v).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left ((W_le_one hp _ _ _).trans
        (one_le_E _ _ _ _)) (by positivity)
    · rw [abs_mul, abs_of_pos ht.1]
      exact mul_le_mul ht.2.le hdt (abs_nonneg _) (by norm_num)
  | @congr G H _ e ih =>
    obtain ⟨C, hC, hd⟩ := ih
    refine ⟨C, hC, fun n y v t ht ht' => ?_⟩
    obtain ⟨hd, hb⟩ := hd n y v t ht ht'
    have he : (fun r => H n r (y + r • v) v) =ᶠ[𝓝 t] fun r => G n r (y + r • v) v := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      rw [e n r hr]
    exact ⟨(hd.hasDerivAt.congr_of_eventuallyEq he).differentiableAt,
      by unfold alongDerivative; rw [he.deriv_eq]; exact hb⟩

/-- Continuity in time along characteristics at the tensor level. -/
theorem UniformWords.phaseAlong_continuous (h : UniformWords p η (fun _ => ε) F)
    (j n : ℕ) (y v : Vel) : ContinuousOn (phaseAlong j (F n) y v) (Icc 0 2) := by
  obtain ⟨A, hA⟩ := exists_reconstruction j
  have hc : ContinuousOn (fun t => evalAxes j (phaseAlong j (F n) y v t)) (Icc 0 2) :=
    continuousOn_pi.mpr (fun J => (phaseD_combination h.smooth j J).continuous h n y v)
  exact (A.continuous.comp_continuousOn hc).congr (fun t _ => (hA _).symm)

/-- The tensor transport derivative is bounded by a multiple of E. -/
theorem UniformWords.phaseAlong_derivative (h : UniformWords p η (fun _ => ε) F)
    (hp : 0 ≤ p) (hε : 0 ≤ ε) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (y v : Vel), ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 →
      DifferentiableAt ℝ (phaseAlong j (F n) y v) t ∧
      ‖deriv (phaseAlong j (F n) y v) t‖ ≤ C * E η t (y + t • v) v := by
  have hb := fun J => (phaseD_combination h.smooth j J).transport hp hε h
  choose C hC hd using hb
  obtain ⟨A, hA⟩ := exists_reconstruction j
  have hs : 0 ≤ ∑ J, C J := Finset.sum_nonneg fun J _ => hC J
  refine ⟨‖A‖ * ∑ J, C J, by positivity, fun n y v t ht ht' => ?_⟩
  let G := fun r => evalAxes j (phaseAlong j (F n) y v r)
  let D := fun J => deriv (fun r => G r J) t
  have hdG : HasDerivAt G D t := hasDerivAt_pi.mpr fun J => (hd J n y v t ht ht').1.hasDerivAt
  have hdA : HasDerivAt (phaseAlong j (F n) y v) (A D) t := by
    refine (A.hasFDerivAt.comp_hasDerivAt t hdG).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun r => (hA _).symm
  refine ⟨hdA.differentiableAt, ?_⟩
  rw [hdA.deriv, mul_assoc]
  apply (A.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hE := zero_le_one.trans (one_le_E η t (y + t • v) v)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hs hE)).mpr
  intro J
  rw [Real.norm_eq_abs]
  exact (hd J n y v t ht ht').2.trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun J _ => hC J) (Finset.mem_univ J)) hE)

/-- Uniform phase bounds for compactness in §5. -/
theorem UniformWords.phaseBounds (h : UniformWords p η (fun _ => ε) F)
    (hp : 0 ≤ p) (hε : 0 ≤ ε) : PhaseBounds F := by
  refine ⟨h.smooth, fun j => ?_⟩
  obtain ⟨C, hC, hb⟩ := h.phase (fun _ => hε) j
  exact ⟨C * ε, fun n t ht x v => (hb n t ht x v).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hε (W_le_one hp _ _ _)) hC)⟩

/-- Compactness can use the same integrable majorant uniformly in the
regularisation index, position and characteristic velocity on bounded sets. -/
theorem UniformWords.transportBounds (h : UniformWords p η (fun _ => ε) F)
    (hp : 0 ≤ p) (hε : 0 ≤ ε) (hη₀ : 0 ≤ η) (hη : η < 1) : TransportBounds F := by
  refine ⟨h.phaseAlong_continuous, fun j R _ => ?_⟩
  obtain ⟨M, hM, he⟩ := E_local_majorant hη₀ hη R
  obtain ⟨C, hC, hd⟩ := h.phaseAlong_derivative hp hε j
  refine ⟨fun t => C * M t, Integrable.const_mul hM C, fun n y v hv t ht ht' => ?_⟩
  obtain ⟨hd, hb⟩ := hd n y v t ht ht'
  exact ⟨hd, hb.trans (mul_le_mul_of_nonneg_left (he _ _ _ hv) hC)⟩

end Boltzmann
