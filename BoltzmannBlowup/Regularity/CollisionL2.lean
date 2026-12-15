module

public import BoltzmannBlowup.Regularity.SharpDerivative
public import BoltzmannBlowup.Phase.SquareWeight

/-!
# Continuity of the collision derivatives in the square norm

For the last paragraph of §2.5 following `eq:product` (2.7),
`collision_derivative_L2` applies the common square-integrable majorant
in moving coordinates directly to mixed phase derivatives of the
collision term. The continuity statement uses the integral of the
squared difference of representatives.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace BoltzmannBlowup.Regular

variable {k : Kernel} {T d : ℝ} {f : Gas}

/-- The majorant remains square integrable at the ceiling of the
critical Sobolev index. -/
theorem collision_jet_majorant (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (hT : T < 1) (l : List Phase) (hl : l.length ≤ ⌈sobolevIndex k⌉₊) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ z,
      |jet (collision k (moving f)) l t z| ≤ C * phaseMajorant z := by
  obtain ⟨A,hA,ha⟩ := collision_differences hf hT l.length
  obtain ⟨B,hB,hb⟩ := QWeight_sobolev k hl
  have hp := prod_nonneg l
  refine ⟨A * (l.map norm).prod * B,by positivity,fun t ht z => ?_⟩
  have hj := (cascade_collision k _).jet_bound (moving_jets hf hc hT) hT ht l.length
    (ha t ht) l rfl z
  refine hj.trans ((mul_le_mul_of_nonneg_left (hb t (ht.2.trans hT.le) z) (by positivity)).trans ?_)
  have h : 1 / bracket z.2 ^ (if l.length = 0 then 6 else 2 : ℕ) ≤ 1 / bracket z.2 ^ 2 :=
    one_div_le_one_div_of_le (pow_pos (bracket_pos _) _)
      (pow_le_pow_right₀ (bracket_one z.2) (by split <;> norm_num))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hB) (Real.exp_pos _).le) (by positivity)).trans_eq ?_
  unfold phaseMajorant Y
  ring

/-- Every phase derivative of the collision operator up to the
ceiling of the critical Sobolev index is square integrable and
continuous in time in the square norm, in characteristic coordinates. -/
theorem collision_derivative_L2 (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (hT : T < 1) (l : List Phase) (hl : l.length ≤ ⌈sobolevIndex k⌉₊) :
    let J := jet (collision k (moving f)) l
    (∀ t ∈ Icc 0 T, Integrable (fun z => J t z ^ 2) (volume.prod volume)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun u =>
      ∫ z, (J u z - J t z)^2 ∂(volume.prod volume)) (𝓝[Icc 0 T] t) (𝓝 0) := by
  intro J
  obtain ⟨V,hV,he⟩ := (cascade_collision k _).jet_member (moving_jets hf hc hT) hT l
  have hJ : ContinuousOn (fun p : ℝ × Phase => J p.1 p.2) (Icc 0 T ×ˢ univ) :=
    (hV.tame (moving_jets hf hc hT) hT).cont.congr fun p hp => congrFun (he _ hp.1) _
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 T) : Continuous (J t) :=
    hJ.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  obtain ⟨C,hC,h⟩ := collision_jet_majorant hf hc hT l hl
  constructor
  · intro t ht
    refine (phaseMajorant_square_integrable.const_mul (C^2)).mono'
      ((h₁ t ht).pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h t ht z) _
  intro t ht
  have h₀ : (∫ _z : Phase, (0 : ℝ) ∂(volume.prod volume)) = 0 := by simp
  conv_rhs => rw [← h₀]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun u z => (J u z - J t z)^2) (f := fun _ => 0)
    _ ?_ ?_ (phaseMajorant_square_integrable.const_mul ((2*C)^2)) ?_
  · filter_upwards [eventually_mem_nhdsWithin] with u hu
    exact (((h₁ u hu).sub (h₁ t ht)).pow 2).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with u hu
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ((add_le_add (h u hu z)
      (h t ht z)).trans_eq (by ring))) _
  · refine Eventually.of_forall fun z => ?_
    have hu : ContinuousOn (fun u => J u z) (Icc 0 T) :=
      hJ.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hu => ⟨hu,mem_univ _⟩)
    simpa only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using
      (((hu t ht).tendsto.sub_const (J t z)).pow 2)

end BoltzmannBlowup.Regular
