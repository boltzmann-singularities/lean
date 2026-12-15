module

public import BoltzmannBlowup.Fluid.PacketJets.Weight
public import BoltzmannBlowup.Fluid.Pulse.Net

/-!
# Pure parameter derivatives on the local ball

For (3.2), `eq:liftdecay`, the two bounds stored in `Lift.Packet` give
the ordinary derivatives and the derivatives along joint linear changes
separately. In the coordinates `move` each line parallel to a parameter
block is of one of these types, even away from the origin. This yields
`Pure.linear` and `Pure.translation` with a uniform cost on the ball.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PacketJets

open Lift

/-- The simultaneous linear changes and velocity shifts in the packet estimates. -/
def jointPoint (p : Phase) (u : LinearPart × Vel) : Phase :=
  (p.1 + u.1 p.1,p.2 + u.1 p.2 + u.2)

/-- Derivatives in the ordinary and the joint directions separately. -/
def Pure (f : Phase → ℝ) (p : Phase) (m : ℕ) (B : ℝ) : Prop :=
  Through f p m B ∧ Through (f ∘ jointPoint p) 0 m B

private theorem through_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] 0) {m : ℕ} {B : ℝ} (hb : 0 ≤ B) :
    Through f x m B := by
  intro i _
  rw [Pulse.jet_zero h i,norm_zero]
  exact hb

/-- Pure bounds on the parameter ball, relative to the weights at
the original point. Below the shell all the derivatives vanish. -/
theorem pure_move (P : Packet) {K : ℝ} (hK : P.K₀ ≤ K) {m L : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ i ≤ m, Pulse.liftConstant P i (2*L) ≤ A) (p : Phase)
    {q : Param} (hq : ‖q‖ ≤ 1/2) :
    Pure (P.A K) (move p q) m (A * (20^L * weight K L p)) := by
  have h₁ := P.one_le.trans hK
  have hp := zero_lt_one.trans_le h₁
  let p' := move p q
  by_cases hz : K ≤ ‖p'.2‖
  · have hw := weight_move h₁ L p hq hz
    have hc (c : ℝ) (hc : c ≤ A) :
        c * K^(-4:ℝ) * bracket (transverse p'.2 p'.1)^(-((2*L:ℕ):ℝ)) *
          bracket (K⁻¹ • p'.1)^(-((2*L:ℕ):ℝ)) ≤ A * (20^L * weight K L p) := by
      simpa only [weight,mul_assoc] using mul_le_mul hc hw (weight_pos hp _ p').le hA
    constructor
    · intro i hi
      exact ((P.bound i (2*L)).choose_spec.2 K hK p'.1 p'.2).trans
        (hc _ ((le_max_left _ _).trans ((le_max_right _ _).trans (ha i hi))))
    · intro i hi
      exact ((P.joint_bound i (2*L)).choose_spec.2 K hK p'.1 p'.2).trans
        (hc _ ((le_max_right _ _).trans ((le_max_right _ _).trans (ha i hi))))
  have hzero : P.A K =ᶠ[𝓝 p'] 0 := by
    have ho : IsOpen {a : Phase | ‖a.2‖ < K} := isOpen_lt continuous_snd.norm continuous_const
    filter_upwards [ho.mem_nhds (lt_of_not_ge hz)] with a h
    exact Classical.byContradiction fun hn => (not_le.mpr h) (P.support K hK a.1 a.2 hn).1
  have ht : Tendsto (jointPoint p') (𝓝 0) (𝓝 p') := by
    have hh : Continuous (jointPoint p') := by unfold jointPoint; fun_prop
    simpa [jointPoint] using hh.tendsto 0
  have hw := weight_pos hp L p
  have ht' : P.A K ∘ jointPoint p' =ᶠ[𝓝 0] 0 := hzero.comp_tendsto ht
  exact ⟨through_zero hzero (by positivity),through_zero ht' (by positivity)⟩

private theorem through_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {x v : E} {m : ℕ} {B D : ℝ}
    (hb : Through f x m B) (hD : 1 ≤ D) (hv : ‖v‖ ≤ D) :
    Through (fun t : ℝ => f (x + t • v)) 0 m (B * D^m) := by
  intro i hi
  refine (Pulse.jet_affine hf (ContinuousLinearMap.toSpanSingleton ℝ v) x i).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  exact mul_le_mul (hb i hi) ((pow_le_pow_left₀ (norm_nonneg _) hv i).trans
    (pow_le_pow_right₀ hD hi)) (by positivity) ((norm_nonneg _).trans (hb i hi))

variable {f : Phase → ℝ} {B D : ℝ} {m : ℕ} {p : Phase} {q : Param}

/-- A translation after the coordinate change has uniformly bounded length. -/
theorem Pure.translation (h : Pure f (move p q) m B) (hf : ContDiff ℝ ∞ f)
    (hq : ‖q‖ ≤ 1/2) (hD : 1 ≤ D) (a : Phase) (ha : ‖a‖ ≤ D) :
    Through (fun t : ℝ => f (move p (q + t • ((0,a) : Param)))) 0 m (B * (2*D)^m) := by
  have ht : ‖diagonal (1+q.1) a‖ ≤ 2*D := by
    have he : diagonal (1+q.1) a = a + diagonal q.1 a := by
      apply Prod.ext <;> simp [diagonal]
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have hd := (diagonal_le q.1 a).trans
      (mul_le_mul ((norm_fst_le q).trans hq) ha (norm_nonneg _) (by norm_num))
    linarith only [hd,ha,hD]
  have he (t : ℝ) : move p (q + t • ((0,a) : Param)) =
      move p q + t • diagonal (1+q.1) a := by
    apply Prod.ext <;> simp [move,diagonal] <;> abel
  simp_rw [he]
  exact through_line hf h.1 (by linarith) ht

/-- A line of linear maps becomes a simultaneous linear perturbation
with uniformly bounded coefficients at the transformed point. -/
theorem Pure.linear (h : Pure f (move p q) m B) (hf : ContDiff ℝ ∞ f)
    (hq : ‖q‖ ≤ 1/2) (hD : 1 ≤ D) (M : LinearPart) (hM : ‖M‖ ≤ D) :
    Through (fun t : ℝ => f (move p (q + t • ((M,0) : Param)))) 0 m (B * (2*D)^m) := by
  let L := M.comp (Ring.inverse (1+q.1))
  have hu := (norm_fst_le q).trans hq
  have ht : ‖(L,(0:Vel))‖ ≤ 2*D := by
    rw [Prod.norm_def,norm_zero,mul_comm]
    exact max_le ((M.opNorm_comp_le _).trans (mul_le_mul hM (change_inverse hu)
      (norm_nonneg _) (zero_le_one.trans hD))) (by linarith)
  have hi (x : Vel) : L ((1+q.1) x) = M x := by
    rw [show L = M.comp (Ring.inverse (1+q.1)) from rfl,ContinuousLinearMap.comp_apply,
      ← mul_apply_eq_comp (Ring.inverse (1+q.1)) (1+q.1),
      Ring.inverse_mul_cancel _ (change_unit hu),one_apply_eq_self]
  have he (t : ℝ) : move p (q + t • ((M,0) : Param)) =
      jointPoint (move p q) (t • (L,(0:Vel))) := by
    apply Prod.ext <;>
      simp only [move,diagonal,jointPoint,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_zero,add_zero,smul_apply,hi] <;>
      simp only [add_apply,smul_apply,add_assoc]
  have hs : ContDiff ℝ ∞ (f ∘ jointPoint (move p q)) :=
    hf.comp (by unfold jointPoint; fun_prop)
  have hb := through_line hs h.2 (by linarith : 1 ≤ 2*D) ht
  simp_rw [he]
  simpa only [Function.comp_apply,zero_add] using hb

end BoltzmannBlowup.Fluid.PacketJets
