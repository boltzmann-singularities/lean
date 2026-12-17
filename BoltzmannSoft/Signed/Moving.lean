module

public import BoltzmannSoft.Signed.Iteration
public import BoltzmannSoft.Regularity.Collision

/-!
# The signed recursion in characteristic coordinates

In §2.4 before `eq:product` (2.8), every signed Picard iterate obeys the
same weighted bound and is continuous jointly in time and phase on any
closed slab before focusing. The collision term at step n supplies the
time integrand for step n+1. The arguments here retain the actual
representatives, so arbitrary phase differences can be taken pointwise.

Main declarations `signed_moving_continuous`, `signed_integrable_pair` and
`signed_picard_continuous`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft.Regular

variable {T t : ℝ}

/-- The time integral of a continuous field is continuous on the same slab,
by rescaling the integration interval to the unit interval. -/
private theorem continuous_integral {U : Field}
    (hU : ContinuousOn (fun p : ℝ × Phase => U p.1 p.2) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Phase => ∫ u in Icc 0 p.1, U u p.2) (Icc 0 T ×ˢ univ) := by
  by_cases hT : 0 ≤ T
  · let F := fun (p : ℝ × Phase) (u : ℝ) => U (min (max (p.1*u) 0) T) p.2
    have hF : Continuous (Function.uncurry F) := by
      exact hU.comp_continuous (f := fun q : (ℝ × Phase) × ℝ =>
        (min (max (q.1.1*q.2) 0) T,q.1.2)) (by fun_prop)
        (fun q => ⟨⟨le_min (le_max_right ..) hT,min_le_right ..⟩,mem_univ _⟩)
    have hc : Continuous (fun p => ∫ u in Icc (0 : ℝ) 1, F p u) :=
      continuous_parametric_integral_of_continuous (f := F) hF isCompact_Icc
    refine (continuous_fst.mul hc).continuousOn.congr ?_
    intro p hp
    have he : (∫ u in Icc (0 : ℝ) 1, F p u) = ∫ u in Icc (0 : ℝ) 1, U (p.1*u) p.2 := by
      refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have h := (mul_le_of_le_one_right hp.1.1 hu.2).trans hp.1.2
      simp only [F,max_eq_left (mul_nonneg hp.1.1 hu.1),min_eq_left h]
    change (∫ u in Icc 0 p.1, U u p.2) = p.1 * ∫ u in Icc (0 : ℝ) 1, F p u
    rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hp.1.1,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    simpa only [mul_zero,mul_one,smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun u => U u p.2) p.1).symm
  · exact fun _ hp => (hT (hp.1.1.trans hp.1.2)).elim

/-- Time-independent Gaussian control of all signed iterates, in moving coordinates. -/
theorem signed_moving_bound (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) (t : ℝ) (z : Phase) :
    |moving (picard (signedMap k d) n) t z| ≤
      2 * d * (profile k z.2 * Real.exp (-‖Y z‖ ^ 2)) := by
  have h : focusY t (z.1 + t • z.2) z.2 = Y z := by unfold focusY Y; module
  simpa only [envelope,h,moving] using (signed_picard_ball k hd hs n).2 t (z.1 + t • z.2) z.2

private theorem signed_line_step (k : Kernel) (d : ℝ) (n : ℕ)
    (hT : T < 1) (h : Tame T (moving (picard (signedMap k d) n)))
    (ht : t ∈ Icc 0 T) (z : Phase) :
    moving (picard (signedMap k d) (n+1)) t z =
      datum k d z.1 z.2 + ∫ u in Icc 0 t, collision k (moving (picard (signedMap k d) n)) u z := by
  have ht' : t ∈ Icc (0:ℝ) 2 := ⟨ht.1,ht.2.trans (hT.le.trans one_le_two)⟩
  refine (signed_picard_equation k d n ht' z.1 z.2).trans (congrArg (datum k d z.1 z.2 + ·) ?_)
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hi := h.integrable h hT incoming (poly_multiplier k) ⟨hu.1,hu.2.trans ht.2⟩ z
  simp only [collision,Pi.sub_apply,outgoing_eq,incoming_eq k _ _ u z hi,moving]

/-- The signed iterates are continuous and Gaussian dominated on each pre-focus slab. -/
theorem signed_moving_tame (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) (hT : T < 1) : Tame T (moving (picard (signedMap k d) n)) := by
  induction n with
  | zero => exact tame_zero T
  | succ n ih =>
    constructor
    · have hc : ContinuousOn
          (fun p : ℝ × Phase => collision k (moving (picard (signedMap k d) n)) p.1 p.2)
          (Icc 0 T ×ˢ univ) :=
        (ih.bilinear ih hT outgoing (poly_multiplier k)).cont.sub
          (ih.bilinear ih hT incoming (poly_multiplier k)).cont
      have h₀ : Continuous (fun p : ℝ × Phase => datum k d p.2.1 p.2.2) :=
        ((datum_analytic k d).contDiff (n := 1)).continuous.comp continuous_snd
      refine (h₀.continuousOn.add (continuous_integral hc)).congr ?_
      intro p hp
      exact signed_line_step k d n hT ih hp.1 p.2
    · refine ⟨2*d,by positivity,0,fun t _ z => (signed_moving_bound k hd hs (n+1) t z).trans ?_⟩
      rw [pow_zero,mul_one]
      refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Real.exp_pos _).le
        (profile_le_one _ _)).trans ?_) (by positivity)
      rw [Real.exp_le_exp]
      linarith only [sq_nonneg ‖Y z‖]

/-- Joint continuity of each signed iterate on any closed pre-focus slab. -/
theorem signed_moving_continuous (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (n : ℕ) (hT : T < 1) :
    ContinuousOn (fun p : ℝ × Phase => moving (picard (signedMap k d) n) p.1 p.2)
      (Icc 0 T ×ˢ univ) :=
  (signed_moving_tame k hd hs n hT).cont

/-- Absolute convergence of both collision integrals of each signed iterate. -/
theorem signed_integrable_pair (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) (ht : t ∈ Ico (0:ℝ) 1) :
    PairIntegrable k (moving (picard (signedMap k d) n)) t := by
  have h := signed_moving_tame k hd hs n ht.2
  exact fun z S => h.integrable h ht.2 S (poly_multiplier k) ⟨ht.1,le_rfl⟩ z

/-- Integrability of the full collision source along each moving trajectory. -/
theorem signed_collision_integrable (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (n : ℕ) (ht : t < 1) (z : Phase) :
    IntegrableOn (fun u => collision k (moving (picard (signedMap k d) n)) u z) (Icc 0 t) := by
  let F := moving (picard (signedMap k d) n)
  have h := signed_moving_tame k hd hs n ht
  have hc (S : Split) :
      ContinuousOn (fun u => bilinear S (multiplier k) F F u z) (Icc 0 t) :=
    (h.bilinear h ht S (poly_multiplier k)).cont.comp
      (f := fun u => (u,z)) (by fun_prop) (fun _ hu => ⟨hu,mem_univ _⟩)
  exact ((hc outgoing).sub (hc incoming)).integrableOn_Icc

/-- The next iterate is the initial datum plus the time integral of the
current collision source in the common moving coordinates of (2.8). -/
theorem signed_moving_equation (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (n : ℕ) (ht : t ∈ Ico (0 : ℝ) 1) (z : Phase) :
    moving (picard (signedMap k d) (n+1)) t z =
      datum k d z.1 z.2 + ∫ u in Icc 0 t, collision k (moving (picard (signedMap k d) n)) u z :=
  signed_line_step k d n ht.2 (signed_moving_tame k hd hs n ht.2) ⟨ht.1,le_rfl⟩ z

/-- Continuity in the original coordinates, including the initial slice. -/
theorem signed_picard_continuous (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (n : ℕ) (hT : T < 1) :
    ContinuousOn (fun p : ℝ × Vel × Vel => picard (signedMap k d) n p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ univ) := by
  let S := fun p : ℝ × Phase => (p.1,p.2.1 - p.1 • p.2.2,p.2.2)
  have hS : Continuous S := by unfold S; fun_prop
  have hm : MapsTo S (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun _ hp => ⟨hp.1,mem_univ _⟩
  refine ((signed_moving_continuous k hd hs n hT).comp hS.continuousOn hm).congr ?_
  intro p _
  simp only [Function.comp_apply,S,moving,sub_add_cancel]

end BoltzmannSoft.Regular
