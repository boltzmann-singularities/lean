module

public import BoltzmannBlowup.Fluid.Regular.Classical

/-!
# A regular solution family on a common time interval

The family in `sec:regular` uses the same truncation and upper bound for
the entire parameter interval. After removing the truncation we retain
its lower solution and the joint continuity in the parameter. The latter
becomes uniform in a weighted norm by the spatial and velocity decay.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology

namespace BoltzmannBlowup.Fluid.Regular

/-- A bounded family of material solutions on which the truncation has
been removed. -/
structure Evolution (ε S B : ℝ) (d : Gas) (H : ℝ → Material) : Prop where
  /-- Nonnegative uniform bound. -/
  nonneg : 0 ≤ B
  /-- Joint continuity with the scalar parameter. -/
  cont : ContinuousOn (fun p : ℝ × ℝ × Phase => H p.1 p.2.1 p.2.2)
    (parameters ε ×ˢ Icc 0 S ×ˢ univ)
  /-- The original truncated integral equation. -/
  truncated : ∀ a ∈ parameters ε, Truncated ε S B (start ε (d a)) (H a)
  /-- The same equation with truncations removed. -/
  mild : ∀ a ∈ parameters ε, Mild ε S B (start ε (d a)) (H a)

variable {ε S B : ℝ} {d : Gas} {H : ℝ → Material}

/-- Select one of the bounded solutions with a fixed parameter. -/
def Evolution.sample (he : Evolution ε S B d H) (a : ℝ) (ha : a ∈ parameters ε) :
    Sample ε S B d := ⟨a,ha,H a,he.mild a ha⟩

/-- A positive velocity envelope at the initial time gives a lower
bound on the whole slab after multiplication by a uniform loss factor. -/
theorem Evolution.physical_bounds (he : Evolution ε S B d H) {L : Vel → ℝ}
    (hL : ∀ v, 0 < L v)
    (hd : ∀ a ∈ parameters ε, ∀ x v, L v ≤ M v + ε * sqrtM v * d a x v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x v,
      c * L v ≤ physical ε (H a) t x v ∧ physical ε (H a) t x v ≤ C * sqrtM v := by
  let K := ε⁻¹ ^ 2 * (B * partnerMass) + 1
  have hB := he.nonneg
  have hK : 0 ≤ K := by
    have := partnerMass_nonneg
    unfold K
    positivity
  refine ⟨Real.exp (-K*S),B+1,by positivity,by positivity,fun a ha t ht x v => ?_⟩
  let z := back ε t (x,v)
  have hi : L v ≤ sqrtM v * start ε (d a) z := by
    change L v ≤ sqrtM v * (sqrtM v + ε * d a z.1 v)
    rw [mul_add,← sq,sqrtM_sq,mul_left_comm (sqrtM _) ε,← mul_assoc]
    exact hd a ha z.1 v
  have h₀ := pos_of_mul_pos_right ((hL v).trans_le hi) (sqrtM_pos _).le
  have ht' := (he.truncated a ha).lower hB h₀ ht
  have hu : H a t z ≤ B+1 :=
    (le_abs_self _).trans (((he.mild a ha).bound t ht z).trans (le_add_of_nonneg_right zero_le_one))
  constructor
  · have hsmall : Real.exp (-K*S) ≤ Real.exp (-K*t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hK))
    refine (mul_le_mul hsmall hi (hL v).le (Real.exp_pos _).le).trans ?_
    rw [mul_comm (Real.exp _),mul_assoc]
    exact mul_le_mul_of_nonneg_left ht' (sqrtM_pos _).le
  · rw [mul_comm (B+1)]
    exact mul_le_mul_of_nonneg_left hu (sqrtM_pos v).le

/-- The physical gas has a uniform positive Maxwellian lower bound
and a uniform Gaussian upper bound. -/
theorem Evolution.gaussian (he : Evolution ε S B d H) (hp : Prepared ε d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x v,
      c * M v ≤ physical ε (H a) t x v ∧ physical ε (H a) t x v ≤ C * sqrtM v := by
  obtain ⟨c,C,hc,hC,h⟩ := he.physical_bounds
    (fun v => div_pos (M_pos v) (by norm_num : (0:ℝ)<2)) hp.lower
  refine ⟨c/2,C,by positivity,hC,fun a ha t ht x v => ?_⟩
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact h a ha t ht x v

/-- Joint continuity of the physical gas, including the parameter. -/
theorem Evolution.physical_cont (he : Evolution ε S B d H) :
    ContinuousOn (fun p : ℝ × ℝ × Phase => physical ε (H p.1) p.2.1 p.2.2.1 p.2.2.2)
      (parameters ε ×ˢ Icc 0 S ×ˢ univ) := by
  refine (continuous_sqrtM.comp continuous_snd.snd.snd).continuousOn.mul ?_
  exact he.cont.comp (f := fun p : ℝ × ℝ × Phase => (p.1,p.2.1,back ε p.2.1 p.2.2))
    (by unfold back freeX; fun_prop) (fun _ hp => ⟨hp.1,hp.2.1,mem_univ _⟩)

private theorem exterior_bound (k : ℕ) {C δ g h m : ℝ} {z : Phase} (hδ : 0 < δ)
    (hz : 2*C / δ ≤ ‖z‖)
    (hg : (1+‖z‖)^(k+1) * |g-m| ≤ C) (hh : (1+‖z‖)^(k+1) * |h-m| ≤ C) :
    bracket z.2 ^ k * |g-h| ≤ δ := by
  have hb := (bracket_le_linear z.2).trans (add_le_add_right (norm_snd_le z) 1)
  have ha : |g-h| ≤ |g-m| + |h-m| := by
    simpa only [sub_sub_sub_cancel_right] using abs_sub (g-m) (h-m)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+‖z‖)
  rw [← mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (bracket_pos _).le hb k) (by positivity)) ha (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_succ',mul_add]
  exact (add_le_add hg hh).trans (by linarith only [(div_le_iff₀ hδ).mp hz,hδ])

/-- Uniform dependence in every polynomial velocity norm. The proof uses
uniform continuity on a compact phase ball and a common exterior bound. -/
theorem Evolution.dependence_all (he : Evolution ε S B d H) (hp : DataCore ε d)
    (hε : 0 < ε) (hS : 0 ≤ S) (k : ℕ) (a : ℝ) (ha : a ∈ parameters ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[parameters ε] a, ∀ t ∈ Icc 0 S, ∀ x v,
      bracket v ^ k * |physical ε (H b) t x v - physical ε (H a) t x v| ≤ δ := by
  obtain ⟨C,_,hc⟩ := hp.physical_decay hε he.nonneg hS (k+1)
  let R := 2*C / δ
  let K := parameters ε ×ˢ Icc 0 S ×ˢ closedBall (0:Phase) R
  let W := fun p : ℝ × ℝ × Phase =>
    bracket p.2.2.2 ^ k * physical ε (H p.1) p.2.1 p.2.2.1 p.2.2.2
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hW : ContinuousOn W K := by
    refine ContinuousOn.mul (by unfold bracket; fun_prop) ?_
    exact he.physical_cont.mono (fun _ h => ⟨h.1,h.2.1,mem_univ _⟩)
  obtain ⟨r,hr,hu⟩ := uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hW) δ hδ
  refine mem_nhdsWithin_iff.mpr ⟨r,hr,?_⟩
  rintro b ⟨hb,hb'⟩ t ht x v
  by_cases hz : ‖(x,v)‖ ≤ R
  · have hball : (x,v) ∈ closedBall (0:Phase) R := by simpa using hz
    have hd : dist (b,t,x,v) (a,t,x,v) < r := by
      rw [Prod.dist_eq]
      exact max_lt hb (by simpa using hr)
    have h := (hu (b,t,x,v) ⟨hb',ht,hball⟩ (a,t,x,v) ⟨ha,ht,hball⟩ hd).le
    simp only [W,Real.dist_eq,← mul_sub,abs_mul,
      abs_of_nonneg (pow_nonneg (bracket_pos _).le _)] at h
    exact h
  · exact exterior_bound k (z := (x,v)) hδ (le_of_not_ge hz)
      (hc (he.sample b hb') t ht (x,v)) (hc (he.sample a ha) t ht (x,v))

/-- Weighted uniform dependence on the scalar parameter. The proof uses
uniform continuity on a compact phase ball and a common exterior bound. -/
theorem Evolution.dependence (he : Evolution ε S B d H) (hp : Prepared ε d)
    (hε : 0 < ε) (hS : 0 ≤ S) (a : ℝ) (ha : a ∈ parameters ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[parameters ε] a, ∀ t ∈ Icc 0 S, ∀ x v,
      bracket v ^ (8:ℕ) * |physical ε (H b) t x v - physical ε (H a) t x v| ≤ δ :=
  he.dependence_all hp.core hε hS 8 a ha δ hδ

end BoltzmannBlowup.Fluid.Regular
