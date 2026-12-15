module

public import BoltzmannBlowup.Signed.Tail
public import BoltzmannBlowup.Phase.SquareWeight

/-!
# Square integrability of the exact collision bound

At the end of §2.5, after `eq:product` (2.7), both factors of the profile
survive differentiation. Theorem `sharpMajorant_square_integrable` treats
the resulting weight itself through the ceiling of the critical index.
Theorem `physical_collision_derivative_L2` differentiates at fixed physical
coordinates and then evaluates along the free lines. The inverse shear
makes the directions depend on time.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace BoltzmannBlowup.Regular

/-- The two-profile majorant in the last paragraph of §2.5, in moving coordinates. -/
def sharpMajorant (k : Kernel) (j : ℕ) (z : Phase) : ℝ :=
  profile k z.2 ^ 2 * width k z.2 ^ j * Real.exp (-(‖Y z‖ ^ 2) / 4)

private theorem sharp_velocity_bound (k : Kernel) {j : ℕ} (hj : j ≤ ⌈sobolevIndex k⌉₊)
    (v : Vel) :
    profile k v ^ 2 * width k v ^ j ≤
      (16 * (Real.exp 1 + 1) ^ 9) * (1 / bracket v ^ 2) := by
  let z : Phase := (-v,v)
  have hr : radius z ≤ 2 * bracket v := by
    simpa only [z,Y,neg_add_cancel,norm_zero,add_zero,mul_one] using radius_le_bracket z
  have h₁ : (radius z ^ cost k) ^ j ≤ radius z ^ 4 := by
    rw [← Real.rpow_mul_natCast (radius_pos z).le, ← Real.rpow_ofNat (radius z) 4]
    exact Real.rpow_le_rpow_of_exponent_le (radius_one z) (cost_sobolev k hj)
  have h₉ : j ≤ 9 := hj.trans (Nat.ceil_le.mpr (by exact_mod_cast (sobolev_index_bounds k).2))
  have h₂ : (Real.exp 1 + 1) ^ j ≤ (Real.exp 1 + 1) ^ 9 :=
    pow_le_pow_right₀ (le_add_of_nonneg_left (Real.exp_pos _).le) h₉
  have hw : 0 < width k v := radial_pos k (bracket_pos v)
  have h₃ : width k v ^ j ≤ (Real.exp 1 + 1) ^ 9 * (2 * bracket v) ^ 4 := by
    refine (pow_le_pow_left₀ hw.le (width_radius k z) j).trans ?_
    rw [mul_pow]
    exact mul_le_mul h₂ (h₁.trans (pow_le_pow_left₀ (radius_pos z).le hr 4))
      (pow_nonneg (Real.rpow_nonneg (radius_pos z).le _) _) (by positivity)
  have hp := pow_le_pow_left₀ (profile_pos k v).le (profile_le_cubic k v) 2
  refine (mul_le_mul hp h₃ (pow_nonneg hw.le _) (sq_nonneg _)).trans_eq ?_
  rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc]
  rw [div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ (bracket_pos v).ne'))
    (pow_ne_zero _ (bracket_pos v).ne')]
  ring

/-- One numerical multiple of the common phase majorant works for every hard
potential and every derivative order up to the ceiling of its critical index. -/
theorem sharpMajorant_le (k : Kernel) {j : ℕ} (hj : j ≤ ⌈sobolevIndex k⌉₊) (z : Phase) :
    sharpMajorant k j z ≤ (16 * (Real.exp 1 + 1) ^ 9) * phaseMajorant z := by
  have he : Real.exp (-(‖Y z‖ ^ 2) / 4) ≤ Real.exp (-(‖Y z‖ ^ 2) / 8) :=
    Real.exp_le_exp.mpr (by linarith only [sq_nonneg ‖Y z‖])
  refine (mul_le_mul (sharp_velocity_bound k hj z.2) he (Real.exp_pos _).le
    (by positivity)).trans_eq ?_
  unfold phaseMajorant Y
  ring

/-- The square of the exact majorant for the phase derivatives of the collision
operator is integrable even at the ceiling of the initial Sobolev index. -/
theorem sharpMajorant_square_integrable (k : Kernel) {j : ℕ} (hj : j ≤ ⌈sobolevIndex k⌉₊) :
    Integrable (fun z => sharpMajorant k j z ^ 2) (volume.prod volume) := by
  have hp : Continuous (fun z : Phase => profile k z.2) :=
    (profile_contDiff k).continuous.comp continuous_snd
  have hw : Continuous (fun z : Phase => width k z.2) :=
    (width_contDiff k).continuous.comp continuous_snd
  have he : Continuous (fun z : Phase => Real.exp (-(‖Y z‖ ^ 2) / 4)) := by
    unfold Y
    fun_prop
  have hc : Continuous (sharpMajorant k j) := ((hp.pow 2).mul (hw.pow j)).mul he
  refine (phaseMajorant_square_integrable.const_mul ((16 * (Real.exp 1 + 1) ^ 9) ^ 2)).mono'
    (hc.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
  have hd : 0 < width k z.2 := radial_pos k (bracket_pos _)
  exact pow_le_pow_left₀ (by unfold sharpMajorant; positivity) (sharpMajorant_le k hj z) _

variable {T t d : ℝ} {k : Kernel} {f : Gas} {F U : Field}

private theorem mixed_continuous (hu : Cascade F U) (hj : PhaseJets T F) (hT : T < 1)
    (l : List Phase) :
    ContinuousOn (fun p : ℝ × Phase => InitialChain.mixed (U p.1) l p.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨V,hV,he⟩ := hu.jet_member hj hT l
  exact (hV.tame hj hT).cont.congr fun p hp => congrFun (he p.1 hp.1) p.2

-- Expand a single transformed direction, retaining any preceding derivatives.
private theorem split_direction (hu : Cascade F U) (hj : PhaseJets T F) (hT : T < 1)
    (ht : t ∈ Icc 0 T) (r l : List Phase) (v : Phase) :
    InitialChain.mixed (U t) (r ++ backward t v :: l) =
      fun z => InitialChain.mixed (U t) (r ++ v :: l) z -
        t * InitialChain.mixed (U t) (r ++ (v.2,0) :: l) z := by
  induction r with
  | nil =>
    funext z
    have he : backward t v = v - t • (v.2, (0 : Vel)) := by
      ext <;> simp [backward]
    have hd : Differentiable ℝ (InitialChain.mixed (U t) l) := by
      apply phase_differentiable
      intro w
      refine ⟨jet U (w::l) t,?_,hu.jet_deriv hj hT ht l w⟩
      exact (mixed_continuous hu hj hT (w::l)).comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
    simp only [List.nil_append,InitialChain.mixed,(hd z).lineDeriv_eq_fderiv,he,
      map_sub,map_smul,smul_eq_mul]
  | cons u r ih =>
    funext z
    simp only [List.cons_append,InitialChain.mixed,ih]
    have h₁ := hu.jet_deriv hj hT ht (r ++ v :: l) u z
    have h₂ := hu.jet_deriv hj hT ht (r ++ (v.2,0) :: l) u z
    unfold HasLineDerivAt at h₁ h₂
    exact (h₁.sub (h₂.const_mul t)).deriv

private theorem transformed_continuous (hu : Cascade F U) (hj : PhaseJets T F) (hT : T < 1)
    (r l : List Phase) :
    ContinuousOn (fun p : ℝ × Phase =>
      InitialChain.mixed (U p.1) (r ++ l.map (backward p.1)) p.2) (Icc 0 T ×ˢ univ) := by
  induction l generalizing r with
  | nil => simpa only [List.map_nil,List.append_nil] using mixed_continuous hu hj hT r
  | cons v l ih =>
    refine ((ih (r ++ [v])).sub
      (continuous_fst.continuousOn.mul (ih (r ++ [(v.2,0)])))).congr ?_
    intro p hp
    simp only [List.map_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact congrFun (split_direction hu hj hT hp.1 r (l.map (backward p.1)) v) p.2

/-- Differentiate the physical collision term first, then evaluate along free lines. -/
def pulledCollisionJet (k : Kernel) (f : Gas) (l : List Phase) : Field :=
  fun t z => InitialChain.mixed
    (fun w => gain k f f t w.1 w.2 - f t w.1 w.2 * loss k f t w.1 w.2) l
    (z.1 + t • z.2,z.2)

/-- The physical phase derivatives become moving derivatives with sheared directions. -/
theorem pulledCollisionJet_eq (k : Kernel) (f : Gas) (l : List Phase) (t : ℝ) (z : Phase) :
    pulledCollisionJet k f l t z = jet (collision k (moving f)) (l.map (backward t)) t z := by
  have he : (fun w : Phase => gain k f f t w.1 w.2 - f t w.1 w.2 * loss k f t w.1 w.2) =
      fun w => collision k (moving f) t (backward t w) := by
    funext w
    simp only [collision,Pi.sub_apply,outgoing_eq,incoming_eq,moving,backward,sub_add_cancel]
  rw [pulledCollisionJet,he,mixed_backward]
  simp only [jet,backward,add_sub_cancel_right,Prod.mk.eta]

/-- All physical phase derivatives of the collision operator through the ceiling
of the critical index are square integrable and vary continuously in the square
norm along free lines, including at time zero. -/
theorem physical_collision_derivative_L2 (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hT : T < 1)
    (l : List Phase) (hl : l.length ≤ ⌈sobolevIndex k⌉₊) :
    let J := pulledCollisionJet k f l
    (∀ t ∈ Icc 0 T, Integrable (fun z => J t z ^ 2) (volume.prod volume)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun u =>
      ∫ z, (J u z - J t z)^2 ∂(volume.prod volume)) (𝓝[Icc 0 T] t) (𝓝 0) := by
  intro J
  have hj := moving_jets hf ((hf.continuousOn hd hs).mono fun _ hp => hp.1) hT
  have hJ : ContinuousOn (fun p : ℝ × Phase => J p.1 p.2) (Icc 0 T ×ˢ univ) := by
    refine (transformed_continuous (cascade_collision k _) hj hT [] l).congr ?_
    intro p _
    exact pulledCollisionJet_eq k f l p.1 p.2
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 T) : Continuous (J t) :=
    hJ.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  obtain ⟨A,_,ha⟩ := collision_phase_bound_uniform hT l.length
  let C := A * (l.map norm).prod
  have h (t : ℝ) (ht : t ∈ Icc 0 T) (z : Phase) :
      |J t z| ≤ C * sharpMajorant k l.length z := by
    have he : focusY t (z.1 + t • z.2) z.2 = Y z := by unfold focusY Y; module
    simpa only [J,pulledCollisionJet,C,sharpMajorant,he] using
      ha k d hd hs f hf t ht l rfl (z.1 + t • z.2,z.2)
  have hi := sharpMajorant_square_integrable k hl
  constructor
  · intro t ht
    refine (hi.const_mul (C^2)).mono'
      ((h₁ t ht).pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h t ht z) _
  intro t ht
  have h₀ : (∫ _z : Phase, (0 : ℝ) ∂(volume.prod volume)) = 0 := by simp
  conv_rhs => rw [← h₀]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun u z => (J u z - J t z)^2) (f := fun _ => 0)
    _ ?_ ?_ (hi.const_mul ((2*C)^2)) ?_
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
