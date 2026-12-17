module

public import Boltzmann.Uniqueness.Comparison
public import Boltzmann.Uniqueness.Hessian
public import Boltzmann.Construction.Uniform
public import Boltzmann.Angular.Finite

/-!
# Velocity estimates for the two comparison terms

The §6 proof uses the bilinear estimate at order zero with the
slightly weaker envelope W'. The second argument of a noncutoff
collision needs a local Hessian bound at the scale L. The first
two word estimates of `eq:uniform` give this bound for f. The other
smooth second argument is the explicit barrier.

Equation (4.6) (`eq:uniform`). See `Uniqueness.barrier_le_factor` and
`Uniqueness.barrier_regular_profile`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open Geometry Set MeasureTheory
open scoped ContDiff

/-- Continuous velocity profile dominated by the indicated envelope. -/
structure Profile (q t : ℝ) (x : Vel) (A : ℝ) (g : Vel → ℝ) : Prop where
  /-- Nonnegative coefficient in the bound. -/
  nonneg : 0 ≤ A
  /-- Continuity of the velocity slice. -/
  continuous : Continuous g
  /-- Pointwise envelope at every velocity. -/
  bound : ∀ w, |g w| ≤ A * W q t x w

/-- The additional local estimate needed on the second argument for (N). -/
structure RegularProfile (N : Bool) (q t : ℝ) (x v : Vel) (A : ℝ) (g : Vel → ℝ) : Prop
    extends Profile q t x A g where
  /-- Second derivatives on the small-jump ball. -/
  derivatives : N = true → ContDiff ℝ 2 g ∧
    ∀ w, ‖w - v‖ ≤ L x v / 16 →
      ‖iteratedFDeriv ℝ 2 g w‖ ≤ A * W q t x v / L x v ^ 2

variable {N : Bool} {p q ξ γ t η K M ε A B ι : ℝ} {g h : Vel → ℝ} {x v : Vel}

/-- The velocity bound on any fixed slice has a polynomial majorant. -/
theorem Profile.tail (hg : Profile q t x A g) (hq : 0 ≤ q) (w : Vel) :
    |g w| ≤ A * bracket w ^ (-q) := by
  have hw := bracket_pos w
  refine (hg.bound w).trans (mul_le_mul_of_nonneg_left ?_ hg.nonneg)
  exact mul_le_of_le_one_right (Real.rpow_nonneg hw.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ H t x w from one_le_bracket _)
      (by unfold m; linarith))

/-- Every finite angular restriction of a pair of profiles has absolutely
integrable gain and loss. -/
theorem Profile.finite {s : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hg : Profile q t x A g) (hh : Profile q t x B h) (hp : Parameters q γ s N) (v : Vel) :
    FiniteScattering (fun r => r ^ γ) μ g h v :=
  finiteScattering_of_tail hp.p_gt hp.γ_gt hp.γ_le
    (fun _ hr => ⟨Real.rpow_nonneg hr _, le_rfl⟩) hg.nonneg hh.nonneg
    (hg.tail (by linarith [hp.p_gt])) (hh.tail (by linarith [hp.p_gt])) v

/-- Relaxation of the envelope. -/
theorem Profile.weaken (hg : Profile p t x A g) (hξ : 0 ≤ ξ) :
    Profile (p - ξ) t x A g :=
  ⟨hg.nonneg, hg.continuous, fun w => (hg.bound w).trans
    (mul_le_mul_of_nonneg_left (W_le_weaken hξ p t x w) hg.nonneg)⟩

/-- Multiplication by a sign preserves a profile estimate. -/
theorem Profile.sign (hg : Profile p t x A g) (hι : |ι| = 1) :
    Profile p t x A (fun w => ι * g w) := by
  refine ⟨hg.nonneg, continuous_const.mul hg.continuous, fun w => ?_⟩
  rw [abs_mul, hι, one_mul]
  exact hg.bound w

/-- Increasing the coefficient preserves the estimate. -/
theorem Profile.mono (hg : Profile p t x A g) (hab : A ≤ B) :
    Profile p t x B g :=
  ⟨hg.nonneg.trans hab, hg.continuous, fun w => (hg.bound w).trans
    (mul_le_mul_of_nonneg_right hab (W_pos _ _ _ _).le)⟩

/-- Relaxation of the envelope including the Hessian bound. -/
theorem RegularProfile.weaken (hg : RegularProfile N p t x v A g) (hξ : 0 ≤ ξ) :
    RegularProfile N (p - ξ) t x v A g := by
  refine ⟨hg.toProfile.weaken hξ, fun hN => ⟨(hg.derivatives hN).1, ?_⟩⟩
  intro w hw
  exact ((hg.derivatives hN).2 w hw).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (W_le_weaken hξ p t x v) hg.nonneg) (sq_nonneg _))

/-- Exactly the first estimate of `eq:uniform`. Its validity for the limit
is a direct consequence of convergence of phase derivatives. No transport
derivative estimates are needed in the uniqueness argument. -/
structure WordEstimates {α : Type*} (p : ℝ) (ε : α → ℝ) (F : α → Gas) : Prop where
  /-- Smooth phase slices on the closed slab. -/
  smooth : PhaseSmooth F
  /-- Uniform weighted estimates on every transport word. -/
  words : ∀ I, Envelope (fun a t x v => ε a * W p t x v) (fun a => word I (F a))

/-- A common estimate for the words through order two. -/
theorem words_two {α : Type*} {F : α → Gas} {ε : α → ℝ}
    (hf : WordEstimates p ε F) (hε : ∀ a, 0 ≤ ε a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x,
      ∀ I : List TransportField, I.length ≤ 2 → ∀ w,
        |word I (F a) t x w| ≤ A * ε a * W p t x w := by
  choose C hC h using (fun I => hf.words I)
  let A := C [] + (∑ Z, C [Z]) + ∑ Z, ∑ Y, C [Z, Y]
  have h₁ : 0 ≤ ∑ Z, C [Z] := Finset.sum_nonneg (fun _ _ => hC _)
  have h₂ : 0 ≤ ∑ Z, ∑ Y, C [Z,Y] := Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => hC _))
  have h' (I : List TransportField) (hI : I.length ≤ 2) : C I ≤ A := by
    unfold A
    match I with
    | [] => linarith only [h₁, h₂]
    | [Z] =>
      have hZ := Finset.single_le_sum (f := fun Z => C [Z]) (fun _ _ => hC _) (Finset.mem_univ Z)
      linarith only [hC [], h₂, hZ]
    | [Z,Y] =>
      have hZ := Finset.single_le_sum (f := fun Z => ∑ Y, C [Z,Y])
        (fun _ _ => Finset.sum_nonneg fun _ _ => hC _) (Finset.mem_univ Z)
      have hY := Finset.single_le_sum (f := fun Y => C [Z,Y]) (fun _ _ => hC _) (Finset.mem_univ Y)
      linarith only [hC [], h₁, hZ, hY]
    | _ :: _ :: _ :: _ => simp at hI
  refine ⟨A, (hC []).trans (h' [] (by simp)), fun a t ht x I hI w => ?_⟩
  rw [mul_assoc]
  exact (h I a t ht x w).trans
    (mul_le_mul_of_nonneg_right (h' I hI) (mul_nonneg (hε a) (W_pos _ _ _ _).le))

/-- A single constant controls the solution as the second argument of Q,
uniformly over every member of the family and every phase point. -/
theorem profiles_of_words {α : Type*} {F : α → Gas} {ε : α → ℝ}
    (N : Bool) (hp : 0 ≤ p) (hf : WordEstimates p ε F) (hε : ∀ a, 0 ≤ ε a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      RegularProfile N p t x v (A * ε a) (F a t x) := by
  obtain ⟨A, hA, hW⟩ := words_two hf hε
  obtain ⟨C, hC, hD⟩ := velocity_hessian_bound hp 0
  let B := max A (C * A)
  have hB := hA.trans (show A ≤ B from le_max_left _ _)
  refine ⟨B, hB, fun a t ht x v => ?_⟩
  have hreg : ContDiff ℝ ∞ (F a t x) :=
    (hf.smooth a t ht).comp (show ContDiff ℝ ∞ (fun z : Vel => (x,z)) by fun_prop)
  refine ⟨⟨mul_nonneg hB (hε a), hreg.continuous, fun w => ?_⟩,
    fun _ => ⟨hreg.of_le (by simp), fun w hw => ?_⟩⟩
  · exact (hW a t ht x [] (by simp) w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hε a)) (W_pos _ _ _ _).le)
  · have h' := hD ht (hf.smooth a t ht) x v (mul_nonneg hA (hε a))
      (by simpa only [pow_zero, mul_one] using hW a t ht x) w hw
    rw [pow_zero, mul_one, ← mul_assoc] at h'
    exact h'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hε a)) (W_pos _ _ _ _).le) (sq_nonneg _))

/-- An envelope coefficient for the comparison barrier and its Hessian. -/
def barrierFactor (q : ℝ) : ℝ := max 1 (barrierHessianConstant q 1) * Real.exp 9

/-- The coefficient absorbs the upper bound for the exponential. -/
theorem exp_le_barrierFactor (q : ℝ) : Real.exp 9 ≤ barrierFactor q :=
  le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)

/-- In particular the barrier coefficient is positive. -/
theorem barrierFactor_pos (q : ℝ) : 0 < barrierFactor q :=
  (Real.exp_pos _).trans_le (exp_le_barrierFactor _)

/-- Comparison with the envelope, uniform in the exponential strength. -/
theorem barrier_le_factor (hη : η < 1) (hM : 0 < M) (hε : 0 < ε)
    (hK : 0 ≤ K) (hs : K * ε ≤ 1) (ht : t ∈ Icc (0 : ℝ) 2) (q : ℝ) (x v : Vel) :
    barrier q η M K ε t x v ≤ barrierFactor q * M * ε * W q t x v := by
  apply (barrier_bounds hη hM.le hε.le hK hs ht q x v).2.trans
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (exp_le_barrierFactor q) hM.le) hε.le) (W_pos _ _ _ _).le

/-- Regularity of the barrier when it appears as the second argument of Q. -/
theorem barrier_regular_profile (N : Bool) (hq : 0 ≤ q)
    (hη₀ : 0 ≤ η) (hη : η < 1) (hM : 0 < M) (hε : 0 < ε)
    (hK : 0 ≤ K) (hs : K * ε ≤ 1) (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    RegularProfile N q t x v (barrierFactor q * M * ε) (barrier q η M K ε t x) := by
  have hreg : ContDiff ℝ 2 (barrier q η M K ε t x) := by
    simpa only [pow_one] using (barrier_velocity_contDiff q η M K ε t x 1).of_le
      (show (2 : WithTop ℕ∞) ≤ ω by simp)
  have hn := barrierFactor_pos q
  refine ⟨⟨by positivity, hreg.continuous, fun w => ?_⟩, fun _ => ⟨hreg, fun w hw => ?_⟩⟩
  · rw [abs_of_pos (barrier_pos hM hε _ _ _ _ _ _)]
    exact barrier_le_factor hη hM hε hK hs ht _ _ _
  · have h' := barrier_hessian hq hη₀ hη hM hε hK hs ht hw 1
    simp only [pow_one] at h'
    refine h'.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    refine (mul_le_mul (le_max_right 1 _) (barrier_bounds hη hM.le hε.le hK hs ht q x v).2
      (barrier_pos hM hε _ _ _ _ _ _).le (zero_le_one.trans (le_max_left _ _))).trans_eq ?_
    unfold barrierFactor
    ring

end Boltzmann.Uniqueness
