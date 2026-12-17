module

public import Landau.Construction.Profile
public import Landau.Data.MovingBound
public import Landau.Data.Sobolev

/-!
# Passing to physical H² and Cᵦ² bounds

Section 4.1 of Theorem 1 (`theo:main`). The moving-coordinate estimates
(3.1) (`eq:norm`) give uniform bounds for ordinary derivatives on any
closed interval before the focus. The shear changes the argument of
every term but preserves the integral of the majorant. To prove H²
continuity we use this moving bound and joint continuity of the
physical derivatives. The main result is `Controlled.phaseRegularity`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Landau

/-- The phase shear varies continuously in operator norm. -/
theorem continuous_shearCLM : Continuous shearCLM := by
  let π₂ := ContinuousLinearMap.snd ℝ Vel Vel
  let J : Phase →L[ℝ] Phase := π₂.prod 0
  have he : shearCLM = fun t => ContinuousLinearMap.id ℝ Phase + t • J := by
    funext t
    ext z <;> simp [J, π₂]
  rw [he]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Undoing the time scaling in a bounded derivative word on a slab where s ≥ δ. -/
theorem NormBound.unscaled {k n : ℕ} {δ s N : ℝ} {g : Phase → ℝ}
    (hg : NormBound k s N g) (hn : n ≤ k) (hN : 0 ≤ N) (hδ : 0 < δ) (hs : δ ≤ s)
    (I : Word n) (q : Phase) :
    |mixed I 1 g q| ≤ N * (1 + δ⁻¹) ^ k * (P q.1 q.2 * D (bracket q.2) ^ k) := by
  have hs0 := hδ.trans_le hs
  have hd := D_pos (bracket_pos q.2)
  have hd1 := one_le_D (one_le_bracket q.2)
  have hp := P_pos q.1 q.2
  have hz : zeta q.1 q.2 ≤ D (bracket q.2) := div_le_self hd.le (one_le_bracket _)
  have ha : 1 ≤ 1 + δ⁻¹ := le_add_of_nonneg_right (by positivity)
  have hl : lam s q.1 q.2 ≤ s * ((1 + δ⁻¹) * D (bracket q.2)) := by
    have hb : 1 ≤ s * δ⁻¹ := by rw [← div_eq_mul_inv, one_le_div hδ]; exact hs
    have hc := le_mul_of_one_le_right (zero_le_one.trans hb) hd1
    unfold lam
    linarith only [hb, hc, mul_le_mul_of_nonneg_left hz hs0.le]
  have hi := hg hn I q
  rw [Bernstein.mixed_eq_pow I s, abs_mul, abs_of_pos (pow_pos hs0 _), weight] at hi
  have hw := (Bernstein.wCount_le I).trans hn
  have hpow := pow_le_pow_left₀ (zero_le_one.trans (one_le_lam hs0.le q.1 q.2)) hl (wCount I)
  rw [mul_pow, mul_pow] at hpow
  have hm := hpow.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_right₀ ha hw) (pow_le_pow_right₀ hd1 hw)
      (by positivity) (by positivity)) (pow_nonneg hs0.le _))
  refine le_of_mul_le_mul_left (hi.trans ?_) (pow_pos hs0 _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hp.le) hN).trans_eq (by ring)

/-- Ordinary phase-derivative estimate in the moving coordinates
up to any prescribed order on a compact slab. -/
theorem NormBound.norm_deriv {k n : ℕ} {δ s N : ℝ} {g : Phase → ℝ}
    (hg : NormBound k s N g) (hn : n ≤ k) (hN : 0 ≤ N) (hδ : 0 < δ) (hs : δ ≤ s)
    (q : Phase) :
    ‖iteratedFDeriv ℝ n g q‖ ≤
      6 ^ n * (N * (1 + δ⁻¹) ^ k * (P q.1 q.2 * D (bracket q.2) ^ k)) :=
  norm_iteratedFDeriv_le_of_mixed (fun I => hg.unscaled hn hN hδ hs I q)

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {T t : ℝ}

/-- The physical density is smooth in phase on every pre-focusing slice. -/
theorem smooth_physical (hg : Controlled ε C g) (ht : t ∈ Ico (0 : ℝ) 1) :
    ContDiff ℝ ∞ (fun z : Phase => physical ε g t z.1 z.2) :=
  (contDiff_const (c := ε)).mul ((hg.smooth t ht).comp (shearCLM (1 - t)).contDiff)

/-- Physical derivatives depend jointly continuously on (t,x,v) up to
the endpoints of every fixed slab. -/
theorem joint_physical (hg : Controlled ε C g) (hT : T ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ContinuousOn (fun p : ℝ × Phase =>
      iteratedFDeriv ℝ n (fun z : Phase => physical ε g p.1 z.1 z.2) p.2)
      (Icc 0 T ×ˢ univ) := by
  let Q := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => Phase) (fun _ => Phase) ℝ
  have hs : Continuous (fun p : ℝ × Phase => shearCLM (1 - p.1)) :=
    continuous_shearCLM.comp (continuous_const.sub continuous_fst)
  have hq : Continuous (fun p : ℝ × Phase => Q (fun _ => shearCLM (1 - p.1))) :=
    Q.cont.comp (continuous_pi fun _ => hs)
  have hx : Continuous (fun p : ℝ × Phase => (p.1, shearCLM (1 - p.1) p.2)) :=
    continuous_fst.prodMk (hs.clm_apply continuous_snd)
  have hd := ((hg.joint T hT).joint n).comp (s := Icc 0 T ×ˢ univ) hx.continuousOn
    (fun p hp => ⟨hp.1, mem_univ _⟩)
  refine ((hq.continuousOn.clm_apply hd).const_smul ε).congr ?_
  intro p hp
  exact iteratedFDeriv_shear (((hg.joint T hT).smooth p.1 hp.1).of_le (by simp))
    ε (1 - p.1) p.2

/-- The common majorant on a compact interval for derivatives through order k. -/
theorem physical_derivative_bound (hg : Controlled ε C g)
    (hT : T ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ n : ℕ, n ≤ k → ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (fun p : Phase => physical ε g t p.1 p.2) z‖ ≤
        A * (P (z.1 + (1 - t) • z.2) z.2 * D (bracket z.2) ^ k) := by
  have hδ := sub_pos.mpr hT.2
  have hε := hg.pos
  have hc := hg.const_pos k
  refine ⟨ε * 6 ^ k * C k * (1 + (1 - T)⁻¹) ^ k * 2 ^ k, by positivity, ?_⟩
  intro t ht n hn z
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hT.2⟩
  have hs := sub_pos.mpr ht'.2
  have hs' := sub_le_self (1 : ℝ) ht.1
  have hm := norm_iteratedFDeriv_shear_le ((hg.smooth t ht').of_le (m := (n : ℕ∞ω)) (by simp))
    ε (1 - t) z
  rw [abs_of_pos hε, abs_of_pos hs] at hm
  refine hm.trans ?_
  let q := shearCLM (1 - t) z
  have hb := (hg.norm k t ht').norm_deriv hn hc.le hδ (sub_le_sub_left ht.2 1) q
  have hd := D_pos (bracket_pos q.2)
  have hp := P_pos q.1 q.2
  have hb' := hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hn) (by positivity))
  have hh : (1 + (1 - t)) ^ n ≤ 2 ^ k :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [hs'] : 1 + (1 - t) ≤ 2) _).trans
      (pow_le_pow_right₀ (by norm_num) hn)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hb' hh (by positivity) (by positivity)) hε.le).trans_eq ?_
  simp only [q, shearCLM_apply]
  ring

private theorem sq_difference_le {E : Type*} [NormedAddCommGroup E]
    {x y : E} {A X Y : ℝ} (hx : ‖x‖ ≤ A * X) (hy : ‖y‖ ≤ A * Y) :
    ‖x - y‖ ^ 2 ≤ (2 * A ^ 2) * X ^ 2 + (2 * A ^ 2) * Y ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (add_le_add hx hy)) 2
  linarith only [h, sq_nonneg (A * X - A * Y)]

private theorem sq_majorant_continuous (A : ℝ) :
    Continuous (fun z : Phase => (2 * A ^ 2) * (P z.1 z.2 * D (bracket z.2) ^ 2) ^ 2) := by
  have hd := D_continuousOn.comp_continuous
    (continuous_bracket.comp (continuous_snd (X := Vel))) (fun z => (bracket_pos z.2).le)
  exact continuous_const.mul ((continuous_P.mul (hd.pow 2)).pow 2)

/-- The full H² and Cᵦ² regularity of the physical solution in Theorem 1.
The H² limit includes continuity at the initial time. -/
theorem phaseRegularity (hg : Controlled ε C g) : PhaseRegularity (physical ε g) := by
  let F := fun t (z : Phase) => physical ε g t z.1 z.2
  intro t ht
  obtain ⟨T, htT, hT1⟩ := exists_between ht.2
  have hT : T ∈ Ico (0 : ℝ) 1 := ⟨ht.1.trans htT.le, hT1⟩
  have htt : t ∈ Icc (0 : ℝ) T := ⟨ht.1, htT.le⟩
  have hslab : ∀ᶠ u in 𝓝[Ico (0 : ℝ) 1] t, u ∈ Icc (0 : ℝ) T := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with u hu hu'
    exact ⟨hu.1, (show u < T from hu').le⟩
  obtain ⟨A, hA, hb⟩ := hg.physical_derivative_bound hT 2
  refine ⟨(hg.smooth_physical ht).of_le (by simp), fun j hj => ?_⟩
  obtain ⟨hsup, hi, _⟩ := derivative_bounds_of_PD2
    ((hg.smooth_physical ht).of_le (by simp)) hA (hb t htt j hj)
  refine ⟨⟨A, hsup⟩, hi, ?_⟩
  let H := fun z : Phase => (2 * A ^ 2) * (P z.1 z.2 * D (bracket z.2) ^ 2) ^ 2
  have hH : Integrable H (volume.prod volume) := by
    simpa only [H, zero_smul, add_zero] using (integrable_sq_PD2 0).const_mul (2 * A ^ 2)
  refine tendsto_zero_of_sheared_bound (H := H) (s := fun u => 1 - u) (r := 1 - t)
    ((continuous_const.sub continuous_id).continuousWithinAt.tendsto)
    hH (sq_majorant_continuous A) (fun _ => by unfold H; positivity) ?_ ?_
  · filter_upwards [hslab] with u hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hT1⟩
    have hc (r) (hr : r ∈ Ico (0 : ℝ) 1) : Continuous (iteratedFDeriv ℝ j (F r)) :=
      (hg.smooth_physical hr).continuous_iteratedFDeriv (by simp)
    exact ⟨(((hc u hu').sub (hc t ht)).norm.pow 2).aestronglyMeasurable,
      fun z => ⟨sq_nonneg _, sq_difference_le (hb u hu j hj z) (hb t htt j hj z)⟩⟩
  · intro z
    have hz : Tendsto (fun u => (u,z)) (𝓝[Ico (0 : ℝ) 1] t)
        (𝓝[Icc (0 : ℝ) T ×ˢ univ] (t,z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousWithinAt.tendsto,
        hslab.mono fun _ hu => ⟨hu, mem_univ _⟩⟩
    have hd : Tendsto (fun u => iteratedFDeriv ℝ j (F u) z) (𝓝[Ico (0 : ℝ) 1] t)
        (𝓝 (iteratedFDeriv ℝ j (F t) z)) :=
      ((hg.joint_physical hT j).continuousWithinAt ⟨htt, mem_univ z⟩).tendsto.comp hz
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((hd.sub_const (iteratedFDeriv ℝ j (F t) z)).norm.pow 2)

end Controlled
end Landau
