module

public import Boltzmann.Fast.Jets
public import Boltzmann.Fast.Parametric

/-!
# Locally uniform velocity decay

All bounds in this file are local in (t,x) and global in v. This form
allows the same differentiation argument for two parts of §5, rapid
decay in velocity off the focusing time and the polynomial bound in
`eq:approx` (1.3) up to the k-th time derivative.

See `Fast.JetDecay.shifted` and `Fast.Joint.view`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology
open scoped ContDiff

/-- A velocity bound, uniform on a relative neighbourhood in time and space. -/
def Decay (S : Set ℝ) (q : ℝ) (f : Gas) : Prop :=
  ∀ t ∈ S, ∀ x : Vel, ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ y in 𝓝[S ×ˢ (univ : Set Vel)] (t, x), ∀ v,
      ‖f y.1 y.2 v‖ ≤ M * bracket v ^ (-q)

/-- The velocity bound on each phase derivative. -/
structure JetDecay (S : Set ℝ) (q : ℝ) (f : Gas) : Prop extends Jets S f where
  /-- The exponent is independent of the derivative order. -/
  bound : ∀ I, Decay S q (chain I f)

/-- Rapid velocity decay on compact time-space sets. -/
def LocalRapid (S : Set ℝ) (f : Gas) : Prop :=
  ∀ q : ℝ, 0 ≤ q → JetDecay S q f

/-- Velocity profile with the integration variable shifted by v. -/
def view (f : Gas) (z : ℝ × Vel × Vel) (w : Vel) : ℝ :=
  f z.1 z.2.1 (z.2.2 + w)

variable {S : Set ℝ} {q q' : ℝ} {f g : Gas} {t : ℝ} {z : ℝ × Vel × Vel}

/-- A stronger exponent also controls each smaller exponent. -/
theorem Decay.weaken (h : Decay S q f) (hq : q' ≤ q) : Decay S q' f := by
  intro t ht x
  obtain ⟨M, hM, h⟩ := h t ht x
  refine ⟨M, hM, ?_⟩
  filter_upwards [h] with y hy v
  exact (hy v).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (one_le_bracket v) (neg_le_neg hq)) hM)

/-- A uniform pointwise estimate is, in particular, locally uniform. -/
theorem decay_uniform {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ S, ∀ x v, ‖f t x v‖ ≤ M * bracket v ^ (-q)) : Decay S q f := by
  refine fun t _ x => ⟨M, hM, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h _ hy.1 _

/-- Replacing a profile outside the slab does not affect decay. -/
theorem Decay.congr (h : Decay S q f) (he : ∀ t ∈ S, f t = g t) : Decay S q g := by
  intro t ht x
  obtain ⟨M, hM, h⟩ := h t ht x
  refine ⟨M, hM, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with y hy hS
  rwa [he y.1 hS.1] at hy

/-- The triangle inequality for locally uniform bounds. -/
theorem Decay.add (hf : Decay S q f) (hg : Decay S q g) : Decay S q (f + g) := by
  intro t ht x
  obtain ⟨M, hM, h₁⟩ := hf t ht x
  obtain ⟨D, hD, h₂⟩ := hg t ht x
  refine ⟨M + D, add_nonneg hM hD, ?_⟩
  filter_upwards [h₁, h₂] with y hy₁ hy₂ v
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hy₁ v) (hy₂ v))

/-- Polynomial decay exponents add under multiplication. -/
theorem Decay.mul (hf : Decay S q f) (hg : Decay S q' g) : Decay S (q + q') (f * g) := by
  intro t ht x
  obtain ⟨M, hM, h₁⟩ := hf t ht x
  obtain ⟨D, hD, h₂⟩ := hg t ht x
  refine ⟨M * D, mul_nonneg hM hD, ?_⟩
  filter_upwards [h₁, h₂] with y hy₁ hy₂ v
  simp only [Pi.mul_apply, norm_mul, neg_add, Real.rpow_add (bracket_pos _)]
  exact (mul_le_mul (hy₁ v) (hy₂ v) (norm_nonneg _) ((norm_nonneg _).trans (hy₁ v))).trans_eq
    (by ring)

/-- A comparable profile has the same decay. -/
theorem JetDecay.congr (hf : JetDecay S q f) (he : ∀ t ∈ S, f t = g t) : JetDecay S q g :=
  ⟨hf.toJets.congr he, fun I => (hf.bound I).congr fun t ht => chain_congr (he t ht) I⟩

/-- Decay is stable under the six phase partial derivatives. -/
theorem JetDecay.axis (hf : JetDecay S q f) (i : PhaseIndex) : JetDecay S q (Fast.axis i f) :=
  ⟨hf.toJets.axis i, fun I => hf.bound (i :: I)⟩

/-- Tensor bounds imply the Cartesian coordinate bounds. -/
theorem jetDecay_of_tensor (h : Jets S f) (hD : ∀ j, ∀ t ∈ S, ∀ x : Vel, ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ y in 𝓝[S ×ˢ (univ : Set Vel)] (t, x), ∀ v,
      ‖phaseD j f y.1 y.2 v‖ ≤ M * bracket v ^ (-q)) : JetDecay S q f := by
  refine ⟨h, fun I t ht x => ?_⟩
  obtain ⟨j, J, rfl⟩ := directions_surj I
  obtain ⟨M, hM, hD⟩ := hD j t ht x
  refine ⟨M, hM, ?_⟩
  filter_upwards [hD, self_mem_nhdsWithin] with y hy hS v
  rw [chain_eval (h.smooth y.1 hS.1)]
  have h₁ (i : PhaseIndex) : ‖phaseAxis i‖ = 1 := by
    cases i <;> simp [phaseAxis, Prod.norm_def, norm_coord]
  have he := (phaseD j f y.1 y.2 v).le_opNorm (fun i => phaseAxis (J i))
  simp only [h₁, Finset.prod_const_one, mul_one] at he
  exact he.trans (hy v)

/-- Cartesian estimates imply the tensor bounds. -/
theorem JetDecay.tensor_bound (h : JetDecay S q f) (j : ℕ) (ht : t ∈ S) (x : Vel) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝[S ×ˢ (univ : Set Vel)] (t, x), ∀ v,
      ‖phaseD j f y.1 y.2 v‖ ≤ M * bracket v ^ (-q) := by
  obtain ⟨R, hR⟩ := exists_reconstruction j
  choose M hM hD using fun J : Fin j → PhaseIndex => h.bound (directions J) t ht x
  have hs : 0 ≤ ∑ J, M J := Finset.sum_nonneg fun J _ => hM J
  refine ⟨‖R‖ * ∑ J, M J, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr hD, self_mem_nhdsWithin] with y hy hS v
  have hV := Real.rpow_nonneg (bracket_pos v).le (-q)
  rw [← hR (phaseD j f y.1 y.2 v), mul_assoc]
  refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hs hV)).mpr
  intro J
  rw [← chain_eval (h.smooth y.1 hS.1)]
  exact (hy J v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun J _ => hM J) (Finset.mem_univ J)) hV)

/-- Recover the two derivatives needed by the inner angular integral,
uniformly in the neighbouring space and time variables. -/
theorem JetDecay.velocity (h : JetDecay S q f) (ht : t ∈ S) (x : Vel) :
    ∃ M, ∀ᶠ y in 𝓝[S ×ˢ (univ : Set Vel)] (t, x), VelocityJet q M (f y.1 y.2) := by
  obtain ⟨M, hM, h₀⟩ := h.bound [] t ht x
  obtain ⟨D, hD, h₂⟩ := h.tensor_bound 2 ht x
  refine ⟨M + D, ?_⟩
  filter_upwards [h₀, h₂, self_mem_nhdsWithin] with y hy₀ hy₂ hS
  refine velocityJet_of_phase (add_nonneg hM hD) (h.smooth _ hS.1) (fun v => ?_) (fun v => ?_)
  · exact (hy₀ v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD)
      (Real.rpow_nonneg (bracket_pos _).le _))
  · exact (hy₂ v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM)
      (Real.rpow_nonneg (bracket_pos _).le _))

/-- In a phase neighbourhood the translations needed to shift the collision
integral have bounded length, uniformly in the integration variable. -/
theorem JetDecay.shifted (h : JetDecay S q f) (hq : 0 ≤ q) (hz : z ∈ S ×ˢ univ) :
    ∃ M, ∀ᶠ y in 𝓝[S ×ˢ univ] z, VelocityJet q M (view f y) := by
  obtain ⟨M, hM⟩ := h.velocity hz.1 z.2.1
  have hp : Tendsto (fun y : ℝ × Vel × Vel => (y.1, y.2.1))
      (𝓝[S ×ˢ univ] z) (𝓝[S ×ˢ univ] (z.1, z.2.1)) :=
    ((continuous_fst.prodMk continuous_snd.fst).continuousWithinAt).tendsto_nhdsWithin
      (fun _ hy => ⟨hy.1, mem_univ _⟩)
  have hv : ∀ᶠ y : ℝ × Vel × Vel in 𝓝[S ×ˢ univ] z, ‖y.2.2‖ < ‖z.2.2‖ + 1 :=
    (continuous_snd.snd.norm.continuousWithinAt (s := S ×ˢ univ) (x := z)).tendsto.eventually
      (gt_mem_nhds (by linarith : ‖z.2.2‖ < ‖z.2.2‖ + 1))
  refine ⟨M * (1 + (‖z.2.2‖ + 1)) ^ q * (1 + (‖z.2.2‖ + 1)) ^ 2, ?_⟩
  filter_upwards [hp.eventually hM, hv] with y hy hy'
  exact hy.shift hq hy'.le

/-- At every fixed relative velocity the translated profile is jointly continuous. -/
theorem Joint.view (h : Joint S f) (w : Vel) :
    ContinuousOn (fun z => Fast.view f z w) (S ×ˢ univ) :=
  ContinuousOn.comp h (f := fun z : ℝ × Vel × Vel => (z.1, z.2.1, z.2.2 + w))
    (by fun_prop) (fun _ hz => ⟨hz.1, mem_univ _⟩)

end Boltzmann.Fast
