module

public import Boltzmann.Fast.Joint
public import Boltzmann.Fast.RapidPair
public import Boltzmann.Data.RapidDef

/-!
# Smoothness off the focus and for the truncated problem

In §5 the moments supply rapid decay in the transported bracket H.
Away from time one, this gives rapid velocity decay on compact sets.
The equation preserves the class at every time order. In §6 the
additional velocity decay supplied by truncation removes the restriction
on time, and the same proof applies on the entire slab.

Section 5 (`sec:limit`). See `Fast.smooth_off_focus` and `Fast.smooth_slab`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {a b p γ s : ℝ} {N : Bool} {S : Set ℝ} {f U : Gas} {g : Vel → Vel → ℝ}

/-- Phase smoothness and joint continuity pass to every time subset. -/
theorem jets_restrict (hf : PhaseRegular 0 f) (hS : S ⊆ Icc 0 2) : Jets S f := by
  have h := jets_slabD hf (le_refl 0)
  rw [slabD_zero] at h
  exact ⟨fun t ht => h.smooth t (hS ht),
    fun I => ContinuousOn.mono (h.joint I) (fun _ hy => ⟨hS hy.1, hy.2⟩)⟩

/-- Convert global rapid decay in a weight dominating the velocity bracket
locally into the precise class needed for the collision operator. -/
theorem localRapid_of_weight (hf : PhaseRegular 0 f) (h : Rapid f U)
    (hS : S ⊆ Icc 0 2) (hu : ∀ t x v, 1 ≤ U t x v)
    (hc : ∀ t ∈ S, ∀ x : Vel, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ y in 𝓝[S ×ˢ (univ : Set Vel)] (t, x), ∀ v, bracket v ≤ C * U y.1 y.2 v) :
    LocalRapid S f := by
  intro q hq
  refine jetDecay_of_tensor (jets_restrict hf hS) ?_
  intro j t ht x
  obtain ⟨C, hC, hc⟩ := hc t ht x
  obtain ⟨M, hM, hb⟩ := h j ⌈q⌉₊
  refine ⟨C ^ q * M, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hc] with y hy hcy v
  have hu' := hu y.1 y.2 v
  have hV : bracket v ^ q ≤ C ^ q * U y.1 y.2 v ^ ⌈q⌉₊ := by
    refine (Real.rpow_le_rpow (bracket_pos _).le (hcy v) hq).trans ?_
    rw [Real.mul_rpow hC.le (zero_le_one.trans hu'), ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu' (Nat.le_ceil q))
      (by positivity)
  rw [Real.rpow_neg (bracket_pos _).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos _) _), mul_comm]
  refine (mul_le_mul_of_nonneg_right hV (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb y.1 (hS hy.1) (y.2, v)) (by positivity)

/-- Away from the focus the two weights are comparable locally in (t,x). -/
theorem localRapid_of_H (hf : PhaseRegular 0 f) (h : Rapid f H)
    (hS : S ⊆ Icc 0 2) (ho : ∀ t ∈ S, t ≠ 1) : LocalRapid S f := by
  refine localRapid_of_weight hf h hS (fun _ _ _ => one_le_bracket _) ?_
  intro t ht x
  let δ := |1 - t| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (ho t ht))))
  have h₁ : Continuous (fun y : ℝ × Vel => |1 - y.1|) := by fun_prop
  have h₂ : Continuous (fun y : ℝ × Vel => bracket y.2) := by unfold bracket; fun_prop
  refine ⟨(2 + bracket x) / δ, div_pos (by linarith [bracket_pos x]) hδ, ?_⟩
  have ht' : δ < |1 - t| := by unfold δ at *; linarith
  have hx : bracket x < bracket x + 1 := by linarith
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (h₁.continuousAt.eventually (lt_mem_nhds ht')),
    eventually_nhdsWithin_of_eventually_nhds (h₂.continuousAt.eventually (gt_mem_nhds hx))]
    with y hy hy₁ hy₂ v
  have hs := hS hy.1
  have h₃ := Geometry.u_mul_V_le (show |1 - y.1| ≤ 1 by
    exact abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩) y.2 v
  have h₄ : 1 ≤ H y.1 y.2 v := one_le_bracket _
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
  refine (mul_le_mul_of_nonneg_right hy₁.le (bracket_pos _).le).trans (h₃.trans ?_)
  have hx' : bracket y.2 < bracket x + 1 := hy₂
  linarith only [hx', h₄, le_mul_of_one_le_right (bracket_pos x).le h₄]

variable (hp : Parameters p γ s N) (L : AngularLaw s N)
include hp

/-- Rapid decay is propagated through the binomial expression. -/
theorem rapid_nonlinear {n : ℕ} (h : ∀ i ≤ n, LocalRapid S (withinD S i f)) :
    LocalRapid S (nonlinear S γ L.μ f n) := by
  refine rapid_sum fun i hi q hq => ?_
  rw [Finset.mem_range] at hi
  exact (rapid_pair L hp (h _ (Nat.sub_le n i)) (h i (by omega)) q hq).smul _

/-- Inductively all pure time derivatives exist and have rapid decay in
velocity, together with all their phase derivatives. -/
theorem rapid_evolution (hab : a < b) (h₀ : Along a b γ L.μ f f)
    (h : LocalRapid (Icc a b) f) (n : ℕ) :
    Evolution (Icc a b) γ L.μ f f n ∧
      ∀ i ≤ n, LocalRapid (Icc a b) (withinD (Icc a b) i f) := by
  induction n with
  | zero =>
    refine ⟨evolution_zero _ _ _ (h 0 le_rfl).toJets, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rwa [withinD_zero]
  | succ n ih =>
    obtain ⟨hE, hD⟩ := ih
    have he := hE.succ L hp hab hE (fun i hi => hD i hi _ (residue_pos hp).le) h₀
    refine ⟨he, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · intro q hq
      exact ((rapid_nonlinear hp L hD q hq).sub ((hD n le_rfl).drift q hq)).congr
        fun t ht => (he.equation n (by omega) t ht).symm
    · exact hD _ (by omega)

/-- Joint smoothness on any closed subinterval where there is rapid decay. -/
theorem smooth_interval (ha : 0 ≤ a) (hb : b ≤ 2) (hab : a < b)
    (hs : Solves γ L.μ g f) (h : LocalRapid (Icc a b) f) :
    ContDiffOn ℝ ∞ (jointGas f) (Icc a b ×ˢ univ) :=
  smooth_of_evolution hab (fun n => (rapid_evolution hp L hab (along_solves hs ha hb) h n).1)

/-- Smoothness off the focus in Theorem 1.1, including the outer endpoints. -/
theorem smooth_off_focus (hf : PhaseRegular 0 f) (hs : Solves γ L.μ g f) (h : Rapid f H) :
    SmoothOffFocus f := by
  have h₀ {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2) (hab : a < b)
      (ho : ∀ t ∈ Icc a b, t ≠ 1) :=
    smooth_interval hp L ha hb hab hs (localRapid_of_H hf h (Icc_subset_Icc ha hb) ho)
  intro z hz
  have h1 := hz.1.1.1
  have h2 := hz.1.1.2
  have ht : z.1 ≠ 1 := hz.1.2
  rcases lt_or_gt_of_ne ht with ht | ht
  · obtain ⟨r, hzr, hr⟩ := exists_between ht
    have hd := h₀ (le_refl 0) (by linarith : r ≤ 2) (h1.trans_lt hzr)
      (fun _ h => (h.2.trans_lt hr).ne) z ⟨⟨h1, hzr.le⟩, mem_univ _⟩
    apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (continuous_fst.continuousAt.eventually (gt_mem_nhds hzr))] with y hy hy'
    exact ⟨⟨hy.1.1.1, hy'.le⟩, mem_univ _⟩
  · obtain ⟨r, hr, hzr⟩ := exists_between ht
    have hd := h₀ (by linarith : 0 ≤ r) (le_refl 2) (hzr.trans_le h2)
      (fun _ h => (hr.trans_le h.1).ne') z ⟨⟨hzr.le, h2⟩, mem_univ _⟩
    apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (continuous_fst.continuousAt.eventually (lt_mem_nhds hzr))] with y hy hy'
    exact ⟨⟨hy'.le, hy.1.1.2⟩, mem_univ _⟩

/-- With the additional velocity moments available for each Schwartz
truncation, the solution is smooth on the full slab, including at one. -/
theorem smooth_slab (hf : PhaseRegular 0 f) (hs : Solves γ L.μ g f)
    (h : Rapid f (fun _ _ v => bracket v)) :
    ContDiffOn ℝ ∞ (jointGas f) (Icc (0 : ℝ) 2 ×ˢ univ) := by
  refine smooth_interval hp L le_rfl le_rfl (by norm_num) hs
    (localRapid_of_weight hf h (Subset.refl _) (fun _ _ v => one_le_bracket v) ?_)
  exact fun _ _ _ => ⟨1, by norm_num, Eventually.of_forall fun _ _ => by simp⟩

end Boltzmann.Fast
