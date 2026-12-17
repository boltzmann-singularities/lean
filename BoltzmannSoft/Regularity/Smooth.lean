module

public import BoltzmannSoft.Regularity.Estimate
public import BoltzmannSoft.Regularity.PhaseFrechet
public import BoltzmannSoft.Regularity.TimeCollision
public import BoltzmannSoft.Regularity.TimeFTC
public import BoltzmannSoft.Regularity.Fixed

/-!
# Joint smoothness on a pre-focus slab

For Theorem 1 (`theo:main`, §2.4, after `eq:product` (2.8)),
the mixed finite differences give continuous phase derivatives of all
orders directly for the solution. Differentiating the integrated equation
then gives a time derivative for every phase derivative. The generated
family of weighted collisions is closed under both operations.
The resulting smoothness from `PreFocus.regular_solution` includes the
initial boundary. `PreFocus.moving_derivative_bound` supplies the uniform
derivative estimate for the critical Sobolev norm.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace BoltzmannSoft.Regular

variable {k : Kernel} {d T : ℝ} {f : Gas}

/-- The finite-difference estimate at the Gaussian rate in (2.8). -/
theorem phase_difference_bound (hf : PreFocus k d f) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j →
      Small l → ∀ z : Phase, |diff (moving f t) l z| ≤ C * (l.map norm).prod * Z k j (1/2) z :=
  good_all hf hT j (1/2) le_rfl (by norm_num)

/-- The Fréchet derivatives are jointly continuous, and each time slice
is smooth in the entire phase space. -/
theorem PreFocus.moving_frechet_smooth (hf : PreFocus k d f) (hT : T < 1) :
    (∀ i : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ i (moving f p.1) p.2)
      (Icc 0 T ×ˢ univ)) ∧ ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (moving f t) :=
  phase_frechet_smooth (hf.moving_cont hT) (phase_difference_bound hf hT)

/-- The exact weight of (2.8) controls the full phase derivative in
operator norm. -/
theorem PreFocus.derivative_Z (hf : PreFocus k d f) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (moving f t) z‖ ≤ C * Z k j (1/2) z := by
  have hb : PhaseBounds k (moving f) T 0 := by
    simpa only [PhaseBounds,zero_add] using phase_difference_bound hf hT
  exact hb.frechet_bound j

/-- The logarithmic factors are unchanged when the location dependence
in the width is absorbed by a small loss of Gaussian decay. -/
theorem PreFocus.moving_derivative_gaussian (hf : PreFocus k d f) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (moving f t) z‖ ≤ C * (profile k z.2 * width k z.2 ^ j) *
        Real.exp (-(‖Y z‖ ^ 2) / 4) := by
  obtain ⟨A,hA,ha⟩ := hf.derivative_Z hT j
  obtain ⟨B,hB,hb⟩ := poly_exp (3*j) (by norm_num : 0 < (1:ℝ)/4)
  refine ⟨A*B,by positivity,fun t ht z => (ha t ht z).trans ?_⟩
  have hw : 0 < width k z.2 := radial_pos k (bracket_pos z.2)
  have hp := profile_pos k z.2
  have h₁ := pow_le_pow_left₀ (radial_pos k (paperRadius_pos z)).le (radial_le_width k z) j
  rw [mul_pow,← pow_mul] at h₁
  have h₂ : (1 + ‖Y z‖) ^ (3*j) * Real.exp (-(1/2:ℝ) * ‖Y z‖ ^ 2) ≤
      B * Real.exp (-(‖Y z‖ ^ 2) / 4) := by
    refine (mul_le_mul_of_nonneg_right (hb _ (norm_nonneg _)) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  unfold Z orderWeight
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ hp.le) (Real.exp_pos _).le) hA.le).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ A * (profile k z.2 * width k z.2 ^ j))
  exact le_trans (le_of_eq (by ring)) (h₃.trans_eq (by ring))

/-- Uniform phase derivative bound at every velocity for the Sobolev
estimate of §2.4. -/
theorem PreFocus.moving_derivative_bound (hf : PreFocus k d f) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (moving f t) z‖ ≤ C * (profile k z.2 * width k z.2 ^ j) := by
  obtain ⟨C,hC,h⟩ := hf.moving_derivative_gaussian hT j
  refine ⟨C,hC,fun t ht z => (h t ht z).trans ?_⟩
  have hw : 0 < width k z.2 := radial_pos k (bracket_pos z.2)
  have hp := profile_pos k z.2
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

/-- All phase derivatives of the mild solution have polynomial Gaussian
bounds, uniformly in time on each closed slab preceding the focus. -/
theorem moving_jets (hf : PreFocus k d f) (hT : T < 1) : PhaseJets T (moving f) := by
  have hj := phase_diff_smooth (hf.moving_cont hT) (phase_difference_bound hf hT)
  refine ⟨fun l => ?_,fun l h t ht z => (hj l).2.1 t ht z h⟩
  obtain ⟨hc,_,C,hC,h⟩ := hj l
  exact tame_of_Z hc hC h

/-- The integrand of the original mild equation belongs to the generated family. -/
theorem cascade_collision (k : Kernel) (F : Field) : Cascade F (collision k F) := by
  have h (S : Split) := Cascade.collide S (poly_multiplier k) (cascade_self F) (cascade_self F)
  simpa only [collision,neg_one_mul,sub_eq_add_neg,Pi.sub_def,Pi.neg_def,Pi.add_def]
    using (h outgoing).add (.scale (-1) (h incoming))

/-- The integrated equation for each phase derivative. -/
theorem jet_equation (hf : PreFocus k d f) (hj : PhaseJets T (moving f))
    (h₀ : 0 < T) (hT : T < 1) (l : List Phase) :
    ∃ W, Cascade (moving f) W ∧ ∀ t ∈ Icc 0 T, ∀ z, jet (moving f) l t z =
      jet (moving f) l 0 z + ∫ u in Icc 0 t, W u z := by
  induction l with
  | nil =>
    refine ⟨_,cascade_collision k (moving f),fun t ht z => ?_⟩
    have h : moving f 0 z = datum k d z.1 z.2 := by
      simp only [moving,zero_smul,add_zero,hf.initial]
    change moving f t z = moving f 0 z + _
    rw [h]
    exact moving_equation hf ⟨ht.1,ht.2.trans_lt hT⟩ z
  | cons v l ih =>
    obtain ⟨W,hW,hw⟩ := ih
    obtain ⟨V,hV,hv⟩ := hW.phase hj hT v
    exact ⟨V,hV,integral_phase_swap h₀ (hW.tame hj hT).cont (hV.tame hj hT).cont
      hw (hj.deriv l v) hv⟩

/-- The family generated by the solution is closed under time
differentiation. Its derivative representatives extend continuously to
the slab endpoints. -/
theorem Cascade.time {U : Field} (hu : Cascade (moving f) U) (hf : PreFocus k d f)
    (hj : PhaseJets T (moving f)) (h₀ : 0 < T) (hT : T < 1) :
    TimeMember T (moving f) U := by
  induction hu with
  | base l =>
    obtain ⟨W,hW,hw⟩ := jet_equation hf hj h₀ hT l
    exact ⟨W,hW,integral_time_deriv (hW.tame hj hT).cont hw⟩
  | zero => exact ⟨_,.zero,fun _ _ _ => hasDerivAt_const _ _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    exact ⟨_,.add hu' hv',fun t ht z => (hd t ht z).add (hg t ht z)⟩
  | scale b _ ih =>
    obtain ⟨U',hu',hd⟩ := ih
    exact ⟨_,.scale b hu',fun t ht z => (hd t ht z).const_mul b⟩
  | collide S ha hu hv ih₁ ih₂ => exact ih₁.collide ih₂ hj h₀ hT S ha hu hv

/-- Joint smoothness in characteristic coordinates on a closed pre-focus slab. -/
theorem moving_smooth (hf : PreFocus k d f)
    (h₀ : 0 < T) (hT : T < 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase => moving f p.1 p.2) (Icc 0 T ×ˢ univ) := by
  have hj := moving_jets hf hT
  have hE := hj.linear hT
  exact regular_family h₀ (Cascade (moving f)) hE.cont hE.add hE.smul
    (fun _ h => h.time hf hj h₀ hT) (fun _ h => h.phase_interior hj hT) _ (cascade_self _)

/-- Smoothness in time, position and velocity up to time zero and
strictly before the focus, as asserted in Theorem 1. -/
theorem PreFocus.regular_solution (hf : PreFocus k d f) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) :=
  contDiffOn_of_moving fun _ h₀ hT => moving_smooth hf h₀ hT

end BoltzmannSoft.Regular
