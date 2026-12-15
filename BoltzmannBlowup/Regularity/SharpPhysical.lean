module

public import BoltzmannBlowup.Regularity.SharpDerivative
public import BoltzmannBlowup.Regularity.ExactProduct

/-!
# Phase derivatives in physical coordinates

The assertions surrounding `eq:product` (2.7) in §2.5 are in the original
position and velocity coordinates. `free_phase_bound_uniform`, `solution_phase_bound`
and `collision_phase_bound` use the transport shear to return to these
coordinates. The estimates apply to arbitrary lists of directions, with
the product of their norms.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannBlowup.Regular

variable {k : Kernel} {T t d : ℝ} {f : Gas} {j : ℕ}

/-- Inverse free shear at time `t`. -/
def backward (t : ℝ) (z : Phase) : Phase := (z.1 - t • z.2,z.2)

/-- The focusing coordinate in physical variables. -/
theorem Y_backward (t : ℝ) (z : Phase) : Y (backward t z) = focusY t z.1 z.2 := by
  unfold Y backward focusY
  module

/-- Free transport changes a mixed derivative by a linear change of the
directions and a shift of the point of evaluation. -/
theorem mixed_backward (t : ℝ) (G : Phase → ℝ) (l : List Phase) (z : Phase) :
    InitialChain.mixed (fun w => G (backward t w)) l z =
      InitialChain.mixed G (l.map (backward t)) (backward t z) := by
  induction l generalizing z with
  | nil => rfl
  | cons v l ih =>
    have he (r : ℝ) : backward t (z + r • v) = backward t z + r • backward t v := by
      apply Prod.ext <;> simp only [backward,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]; module
    simp only [List.map_cons,InitialChain.mixed,lineDeriv,ih,he]

/-- The loss in the product of the direction norms is at most two per direction. -/
theorem backward_cost (ht : t ∈ Icc (0 : ℝ) 1) (l : List Phase) :
    ((l.map (backward t)).map norm).prod ≤ 2 ^ l.length * (l.map norm).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hv : ‖backward t v‖ ≤ 2 * ‖v‖ := by
      rw [Prod.norm_def]
      apply max_le
      · refine (norm_sub_le v.1 (t • v.2)).trans ?_
        rw [norm_smul,Real.norm_of_nonneg ht.1]
        linarith only [norm_fst_le v,norm_snd_le v,mul_le_of_le_one_left (norm_nonneg v.2) ht.2]
      · exact (norm_snd_le v).trans (by linarith only [norm_nonneg v])
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    exact (mul_le_mul hv ih (prod_nonneg _) (by positivity)).trans_eq (by ring)

private theorem datum_vector (k : Kernel) (d : ℝ) (l : List Phase) :
    ∃ u : Fin l.length → Phase, (∏ i, ‖u i‖) = (l.map norm).prod ∧
      ∀ z, iteratedFDeriv ℝ l.length (fun p : Phase => datum k d p.1 p.2) z u =
        InitialChain.mixed (fun p => datum k d p.1 p.2) l z := by
  induction l with
  | nil => exact ⟨0,by simp,fun _ => rfl⟩
  | cons v l ih =>
    obtain ⟨u,hu,he⟩ := ih
    rw [List.length_cons]
    refine ⟨Fin.cons v u,?_,fun z => ?_⟩
    · simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,hu,List.map_cons,List.prod_cons]
    · have hd : DifferentiableAt ℝ
          (iteratedFDeriv ℝ l.length (fun p : Phase => datum k d p.1 p.2)) z :=
        ContDiff.differentiable_iteratedFDeriv (m := l.length) (n := ((l.length + 1 : ℕ) : ℕ∞ω))
          (by exact_mod_cast Nat.lt_succ_self _) (datum_analytic k d).contDiff z
      rw [hd.iteratedFDeriv_succ_apply_left',InitialChain.mixed,← funext he,
        Fin.cons_zero,Fin.tail_cons]
      exact ((hd.continuousMultilinear_apply_const u).lineDeriv_eq_fderiv (v := v)).symm

/-- The time-independent sharper Gaussian bound implies the weight of (2.7). -/
theorem sharp_paper (k : Kernel) (j : ℕ) (ht : 0 ≤ t) {c : ℝ} (hc : 3/4 ≤ c)
    (z : Phase) : sharpWeight k j 0 c z ≤ paperWeight k j t z := by
  have hd : width k z.2 ≤ radialWidth k (paperRadius z) := by
    have h := radial_scale k (A := 1) le_rfl (bracket_pos z.2) (paperRadius_pos z)
      (by rw [one_mul]; exact le_add_of_nonneg_right (norm_nonneg (Y z)))
    simpa only [one_pow,one_mul,width,radialWidth] using h
  have he : Real.exp (-c * ‖Y z‖^2) ≤ Real.exp (-((3-t)/4) * ‖Y z‖^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ht,hc]) (sq_nonneg _))
  unfold sharpWeight tailOrder paperWeight
  rw [pow_zero,mul_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radial_pos k (bracket_pos z.2)).le hd j) (profile_pos ..).le) he
    (Real.exp_pos _).le (mul_nonneg (profile_pos ..).le
      (pow_nonneg (radial_pos k (paperRadius_pos z)).le j))


/-- The free estimate with the exact weights has one numerical
constant at each order, independent of both kernel and amplitude. -/
theorem free_phase_bound_uniform (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ l : List Phase, l.length = j → ∀ z,
      |InitialChain.mixed (fun w => free k d t w.1 w.2) l z| ≤
        C * |d| * (l.map norm).prod * paperWeight k j t (backward t z) := by
  obtain ⟨C,hC,h⟩ := sharp_datum_op_uniform j
  refine ⟨C * 2 ^ j,by positivity,fun k d t ht l hl z => ?_⟩
  let G := fun w : Phase => datum k d w.1 w.2
  change |InitialChain.mixed (fun w => G (backward t w)) l z| ≤ _
  rw [mixed_backward]
  let a := l.map (backward t)
  have ha : a.length = j := by simp [a,hl]
  obtain ⟨u,hu,he⟩ := datum_vector k d a
  unfold G
  rw [← he,← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ a.length (fun p : Phase => datum k d p.1 p.2)
    (backward t z)).le_opNorm u).trans ?_
  have hc : (a.map norm).prod ≤ 2 ^ j * (l.map norm).prod := by
    simpa only [hl] using backward_cost ht l
  rw [hu,ha]
  have h₁ := (h k d (backward t z)).trans (mul_le_mul_of_nonneg_left
    (sharp_paper k j ht.1 (by norm_num : (3 : ℝ)/4 ≤ 1) (backward t z)) (by positivity))
  exact (mul_le_mul h₁ hc (prod_nonneg a) ((norm_nonneg _).trans h₁)).trans_eq (by ring)

/-- The free solution obeys the exact weight of §2.5, with a constant
independent of the amplitude. -/
theorem free_phase_bound (k : Kernel) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ l : List Phase, l.length = j → ∀ z,
      |InitialChain.mixed (fun w => free k d t w.1 w.2) l z| ≤
        C * |d| * (l.map norm).prod * paperWeight k j t (backward t z) := by
  obtain ⟨C,hC,h⟩ := free_phase_bound_uniform j
  exact ⟨C,hC,h k⟩

/-- The solution obeys the exact phase derivative estimate of §2.5. -/
theorem solution_phase_bound (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (h₀ : 0 ≤ T) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
      |InitialChain.mixed (fun w => f t w.1 w.2) l z| ≤
        C * (l.map norm).prod * paperWeight k j t (backward t z) := by
  obtain ⟨C,hC,h⟩ := moving_derivative hf hc h₀ hT j
  refine ⟨C * 2 ^ j,by positivity,fun t ht l hl z => ?_⟩
  have he : (fun w : Phase => f t w.1 w.2) = fun w => moving f t (backward t w) := by
    funext w
    simp only [moving,backward,sub_add_cancel]
  rw [he,mixed_backward]
  have hb := backward_cost ⟨ht.1,ht.2.trans hT.le⟩ l
  rw [hl] at hb
  refine (h t ht (l.map (backward t)) (by simp [hl]) (backward t z)).trans ?_
  have hw := prod_nonneg l
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb hC) (sharp_paper k j ht.1 le_rfl _)
    (sharpWeight_pos ..).le (by positivity)).trans_eq (by ring)

/-- The full two-tail estimate of §2.5, for every order and every list
of directions in the original phase coordinates. -/
theorem collision_phase_bound (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (h₀ : 0 ≤ T) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
      |InitialChain.mixed
          (fun w => gain k f f t w.1 w.2 - f t w.1 w.2 * loss k f t w.1 w.2) l z| ≤
        C * (l.map norm).prod * (profile k z.2 ^ 2 * width k z.2 ^ j *
          Real.exp (-(‖focusY t z.1 z.2‖ ^ 2)/4)) := by
  obtain ⟨C,hC,h⟩ := collision_derivative hf hc h₀ hT j
  refine ⟨C * 2 ^ j,by positivity,fun t ht l hl z => ?_⟩
  have he : (fun w : Phase => gain k f f t w.1 w.2 - f t w.1 w.2 * loss k f t w.1 w.2) =
      fun w => collision k (moving f) t (backward t w) := by
    funext w
    simp only [collision,Pi.sub_apply,outgoing_eq,incoming_eq,moving,backward,sub_add_cancel]
  rw [he,mixed_backward]
  have hb := backward_cost ⟨ht.1,ht.2.trans hT.le⟩ l
  rw [hl] at hb
  refine (h t ht (l.map (backward t)) (by simp [hl]) (backward t z)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC)
    (mul_nonneg (profile_pos ..).le (sharpWeight_pos ..).le)).trans_eq ?_
  rw [sharpWeight,tailOrder,Y_backward]
  change C * _ * (profile k z.2 * (profile k z.2 * width k z.2 ^ j * bracket z.2 ^ 0 * _)) = _
  ring_nf

end BoltzmannBlowup.Regular
