module

public import Boltzmann.Fast.Decay

/-!
# Phase regularity under algebraic operations

This is used in §5 to control the binomial sum and the transport drift.
All operations preserve joint continuity. Multiplication adds decay
exponents, so multiplying by a velocity coordinate loses one power.

Section 5 (`sec:limit`). See `Fast.Jets.drift` and `Fast.LocalRapid.drift`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology
open scoped ContDiff

variable {S : Set ℝ} {q r t : ℝ} {f g : Gas}

/-- Transfer continuity across equality of the relevant time slices. -/
theorem Joint.congr (h : Joint S f) (he : ∀ t ∈ S, f t = g t) : Joint S g :=
  ContinuousOn.congr h fun z hz => congrFun (congrFun (he z.1 hz.1).symm z.2.1) z.2.2

/-- Coordinate derivatives are additive on smooth time slices. -/
theorem axis_add (hf : ContDiff ℝ ∞ (atTime f t)) (hg : ContDiff ℝ ∞ (atTime g t))
    (i : PhaseIndex) : axis i (f + g) t = (axis i f + axis i g) t := by
  funext x v
  unfold axis atTime
  unfold atTime at hf hg
  simp only [Pi.add_apply]
  rw [fderiv_fun_add (hf.differentiable (by simp) (x,v))
    (hg.differentiable (by simp) (x,v))]
  rfl

/-- Additivity of scalar phase derivatives at every order. -/
theorem chain_add (hf : ContDiff ℝ ∞ (atTime f t)) (hg : ContDiff ℝ ∞ (atTime g t))
    (I : List PhaseIndex) : chain I (f + g) t = (chain I f + chain I g) t := by
  induction I generalizing f g with
  | nil => rfl
  | cons i I ih =>
    exact (chain_congr (axis_add hf hg i) I).trans (ih (axis_smooth hf i) (axis_smooth hg i))

/-- A Leibniz rule for each phase coordinate. -/
theorem axis_mul (hf : ContDiff ℝ ∞ (atTime f t)) (hg : ContDiff ℝ ∞ (atTime g t))
    (i : PhaseIndex) : axis i (f * g) t = (axis i f * g + f * axis i g) t := by
  funext x v
  unfold axis atTime
  unfold atTime at hf hg
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [fderiv_fun_mul (hf.differentiable (by simp) (x,v))
    (hg.differentiable (by simp) (x,v))]
  simp [smul_eq_mul, add_comm, mul_comm]

/-- The identity used to induct on the length in the product rule. -/
theorem chain_mul_cons (hf : ContDiff ℝ ∞ (atTime f t)) (hg : ContDiff ℝ ∞ (atTime g t))
    (i : PhaseIndex) (I : List PhaseIndex) :
    chain (i :: I) (f * g) t =
      (chain I (axis i f * g) + chain I (f * axis i g)) t :=
  (chain_congr (axis_mul hf hg i) I).trans
    (chain_add (f := axis i f * g) (g := f * axis i g)
      ((axis_smooth hf i).mul hg) (hf.mul (axis_smooth hg i)) I)

/-- Addition preserves the phase regularity class. -/
theorem Jets.add (hf : Jets S f) (hg : Jets S g) : Jets S (f + g) := by
  refine ⟨fun t ht => (hf.smooth _ ht).add (hg.smooth _ ht), fun I => ?_⟩
  have h : Joint S (Fast.chain I f + Fast.chain I g) :=
    ContinuousOn.add (hf.joint I) (hg.joint I)
  exact h.congr fun t ht => (chain_add (hf.smooth t ht) (hg.smooth t ht) I).symm

/-- Addition of fields with the same velocity decay. -/
theorem JetDecay.add (hf : JetDecay S q f) (hg : JetDecay S q g) : JetDecay S q (f + g) :=
  ⟨hf.toJets.add hg.toJets, fun I => ((hf.bound I).add (hg.bound I)).congr
    fun t ht => (chain_add (hf.smooth t ht) (hg.smooth t ht) I).symm⟩

/-- Multiplication preserves the phase regularity class. -/
theorem Jets.mul (hf : Jets S f) (hg : Jets S g) : Jets S (f * g) := by
  refine ⟨fun t ht => (hf.smooth _ ht).mul (hg.smooth _ ht), fun I => ?_⟩
  induction I generalizing f g with
  | nil => exact ContinuousOn.mul hf.continuous hg.continuous
  | cons i I ih =>
    have h : Joint S (Fast.chain I (Fast.axis i f * g) + Fast.chain I (f * Fast.axis i g)) :=
      ContinuousOn.add (ih (hf.axis i) hg) (ih hf (hg.axis i))
    exact h.congr fun t ht => (chain_mul_cons (hf.smooth t ht) (hg.smooth t ht) i I).symm

/-- On products the powers of the velocity brackets add. -/
theorem JetDecay.mul (hf : JetDecay S q f) (hg : JetDecay S r g) :
    JetDecay S (q + r) (f * g) := by
  refine ⟨hf.toJets.mul hg.toJets, fun I => ?_⟩
  induction I generalizing f g with
  | nil => exact (hf.bound []).mul (hg.bound [])
  | cons i I ih =>
    exact ((ih (hf.axis i) hg).add (ih hf (hg.axis i))).congr fun t ht =>
      (chain_mul_cons (hf.smooth t ht) (hg.smooth t ht) i I).symm

/-- The constant gas. -/
def constGas (c : ℝ) : Gas := fun _ _ _ => c

/-- A constant has zero first derivative. -/
theorem axis_constant (i : PhaseIndex) (c : ℝ) : axis i (constGas c) = constGas 0 := by
  funext t x v
  unfold axis atTime constGas
  simp

/-- Every Cartesian derivative of a constant is constant. -/
theorem chain_constant (I : List PhaseIndex) (c : ℝ) : ∃ d, chain I (constGas c) = constGas d := by
  induction I generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons i I ih =>
    rw [chain_cons, axis_constant]
    exact ih 0

/-- Constant profiles have velocity growth at most zero or any larger power. -/
theorem jetDecay_constant (S : Set ℝ) (hq : q ≤ 0) (c : ℝ) : JetDecay S q (constGas c) := by
  refine ⟨⟨fun _ _ => contDiff_const, fun I => ?_⟩, fun I => ?_⟩
  · obtain ⟨d, he⟩ := chain_constant I c
    rw [he]
    exact continuousOn_const
  · obtain ⟨d, he⟩ := chain_constant I c
    rw [he]
    apply decay_uniform (norm_nonneg d)
    exact fun _ _ _ v => le_mul_of_one_le_right (norm_nonneg d)
      (Real.one_le_rpow (one_le_bracket v) (neg_nonneg.mpr hq))

/-- Multiplication by a real number preserves phase regularity. -/
theorem Jets.smul (hf : Jets S f) (c : ℝ) : Jets S (c • f) :=
  (jetDecay_constant S (le_refl 0) c).toJets.mul hf

/-- Multiplication by a real number does not affect velocity decay. -/
theorem JetDecay.smul (hf : JetDecay S q f) (c : ℝ) : JetDecay S q (c • f) := by
  have h := (jetDecay_constant S (le_refl 0) c).mul hf
  rw [zero_add] at h
  exact h

/-- Subtracting profiles preserves phase regularity. -/
theorem Jets.sub (hf : Jets S f) (hg : Jets S g) : Jets S (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- Subtracting profiles preserves velocity decay. -/
theorem JetDecay.sub (hf : JetDecay S q f) (hg : JetDecay S q g) : JetDecay S q (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- Finite sums preserve the regularity of the phase derivatives. -/
theorem jets_sum {ι : Type*} {A : Finset ι} {F : ι → Gas}
    (h : ∀ i ∈ A, Jets S (F i)) : Jets S (∑ i ∈ A, F i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (jetDecay_constant S (le_refl 0) 0).toJets
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i A)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Finite sums preserve rapid decay. -/
theorem rapid_sum {ι : Type*} {A : Finset ι} {F : ι → Gas}
    (h : ∀ i ∈ A, LocalRapid S (F i)) : LocalRapid S (∑ i ∈ A, F i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro q _
    refine ⟨(jetDecay_constant S (le_refl 0) 0).toJets, fun I => ?_⟩
    have hz : chain I 0 = 0 := by
      induction I using List.reverseRecOn with
      | nil => rfl
      | append_singleton I i ih =>
        rw [chain_last, ih]
        exact axis_constant i 0
    rw [hz]
    apply decay_uniform (le_refl 0)
    simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi]
    intro q hq
    exact (h i (Finset.mem_insert_self i A) q hq).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) q hq)

/-- A velocity-coordinate coefficient in the drift. -/
def velocity (i : Fin 3) : Gas := fun _ _ v => v i

/-- Every derivative of a linear velocity coefficient is constant. -/
theorem axis_velocity (j : PhaseIndex) (i : Fin 3) :
    axis j (velocity i) = constGas (component (.inr i) (phaseAxis j)) := by
  have he (t) : atTime (velocity i) t = component (.inr i) := rfl
  funext t x v
  rw [axis, he, ContinuousLinearMap.fderiv]
  rfl

/-- A velocity coordinate and all its derivatives cost one bracket. -/
theorem jetDecay_velocity (S : Set ℝ) (i : Fin 3) : JetDecay S (-1) (velocity i) := by
  refine ⟨⟨fun _ _ => (component (.inr i)).contDiff, fun I => ?_⟩, fun I => ?_⟩
  · cases I with
    | nil => exact ((component (.inr i)).continuous.comp continuous_snd).continuousOn
    | cons j I =>
      rw [chain_cons, axis_velocity]
      exact (jetDecay_constant S (le_refl 0) _).joint I
  · cases I with
    | nil =>
      apply decay_uniform zero_le_one
      intro _ _ _ v
      rw [neg_neg, Real.rpow_one, one_mul]
      exact (PiLp.norm_apply_le v i).trans (norm_le_bracket v)
    | cons j I =>
      rw [chain_cons, axis_velocity]
      exact (jetDecay_constant S (by norm_num) _).bound I

/-- The drift expressed using the three spatial translations. -/
theorem drift_sum (f : Gas) :
    drift f = ∑ i : Fin 3, velocity i * axis (.inl i) f := by
  funext t x v
  have he : (v, (0 : Vel)) = ∑ i : Fin 3, v i • phaseAxis (.inl i) := by
    apply Prod.ext
    · simp [Prod.fst_sum, phaseAxis, sum_coord]
    · simp [Prod.snd_sum, phaseAxis]
  rw [drift, he, map_sum]
  simp only [Finset.sum_apply, Pi.mul_apply, map_smul, smul_eq_mul]
  rfl

/-- Joint continuity of all phase derivatives of the drift. -/
theorem Jets.drift (h : Jets S f) : Jets S (Fast.drift f) := by
  rw [drift_sum]
  exact jets_sum fun i _ => (jetDecay_velocity S i).toJets.mul (h.axis _)

/-- Locally uniform rapid decay absorbs the one-power loss from transport. -/
theorem LocalRapid.drift (h : LocalRapid S f) : LocalRapid S (Fast.drift f) := by
  rw [drift_sum]
  refine rapid_sum (fun i _ q hq => ?_)
  have he := (jetDecay_velocity S i).mul ((h (q + 1) (by linarith)).axis (.inl i))
  rwa [show (-1 : ℝ) + (q + 1) = q by ring] at he

end Boltzmann.Fast
