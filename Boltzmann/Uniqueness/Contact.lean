module

public import Boltzmann.Equation
public import Boltzmann.Data.Moments
public import Boltzmann.Construction.Barrier
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Attainment of a first contact in unbounded phase space

In §6 the competitor has an arbitrary bound by W. The quotient by
the slightly weaker W' vanishes uniformly at phase infinity. The
argument below applies the extreme value theorem to the contact set
on a compact cylinder, so it works for both angular laws.

Section 6 (`sec:consequences`). See `Uniqueness.barrier_tail` and `Uniqueness.first_contact`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open Geometry Set Metric Topology Filter

/-- Joint continuity of a gas on a closed time interval. -/
def OnSlab (f : Gas) (l r : ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc l r ×ˢ univ)

variable {h B : Gas} {p ξ η M K ε l r T : ℝ}

/-- Restriction to a smaller slab. -/
theorem OnSlab.mono {l' r' : ℝ} (hf : OnSlab h l r) (hl : l ≤ l') (hr : r' ≤ r) :
    OnSlab h l' r' :=
  ContinuousOn.mono hf (prod_mono (Icc_subset_Icc hl hr) Subset.rfl)

/-- Continuity restricted to a fixed phase point. -/
theorem OnSlab.time (hf : OnSlab h l r) (x v : Vel) :
    ContinuousOn (fun t => h t x v) (Icc l r) :=
  ContinuousOn.comp hf (f := fun t => (t, x, v)) (by fun_prop) (fun _ ht => ⟨ht, mem_univ _⟩)

/-- Continuity in velocity along a time slice. -/
theorem OnSlab.velocity (hf : OnSlab h l r) {t : ℝ} (ht : t ∈ Icc l r) (x : Vel) :
    Continuous (h t x) :=
  ContinuousOn.comp_continuous hf (f := fun v => (t, x, v)) (by fun_prop)
    (fun _ => ⟨ht, mem_univ _⟩)

/-- The comparison function is jointly continuous even across t = 1. -/
theorem barrier_continuous (hη : η < 1) :
    OnSlab (barrier p η M K ε) l r := by
  have hV : Continuous bracket := by unfold bracket; fun_prop
  have hW : Continuous (fun z : ℝ × Vel × Vel => W p z.1 z.2.1 z.2.2) := by
    unfold W
    exact ((hV.comp continuous_snd.snd).rpow_const
      (fun _ => Or.inl (bracket_pos _).ne')).mul ((hV.comp
        (show Continuous (fun z : ℝ × Vel × Vel => Y z.1 z.2.1 z.2.2) by unfold Y; fun_prop)).rpow_const
          (fun _ => Or.inl (bracket_pos _).ne'))
  have hsp : Continuous (fun z : ℝ × Vel × Vel => phiSpace η z.2.1 z.2.2) := by
    unfold phiSpace
    exact ((continuous_snd.fst.inner continuous_snd.snd).div
      ((hV.comp continuous_snd.fst).mul (hV.comp continuous_snd.snd))
      (fun _ => (mul_pos (bracket_pos _) (bracket_pos _)).ne')).mul
      (continuous_const.sub (((hV.comp continuous_snd.fst).rpow_const
        (fun _ => Or.inl (bracket_pos _).ne')).div_const _))
  have hF := continuous_F hη
  have hφ : Continuous (fun z : ℝ × Vel × Vel => phi η z.1 z.2.1 z.2.2) := by
    unfold phi
    fun_prop
  exact (show Continuous (fun z : ℝ × Vel × Vel =>
    barrier p η M K ε z.1 z.2.1 z.2.2) by unfold barrier; fun_prop).continuousOn

/-- Decreasing p in both exponents increases the weight. -/
theorem W_le_weaken (hξ : 0 ≤ ξ) (p t : ℝ) (x v : Vel) :
    W p t x v ≤ W (p - ξ) t x v := by
  have hv := bracket_pos v
  have hh : 0 < H t x v := bracket_pos _
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) (by linarith))
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ H t x v from one_le_bracket _)
      (by unfold m; linarith)) (by positivity) (by positivity)

/-- Outside a compact ball the comparison is strict, uniformly in time. -/
theorem barrier_tail {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, |h t x v| ≤ D * W p t x v)
    (hT : T ≤ 2) (hξ : 0 < ξ) (hη : η < 1) (hM : 0 < M) (hε : 0 < ε)
    (hK : 0 ≤ K) (hsmall : K * ε ≤ 1) :
    ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, R ≤ ‖(x, v)‖ →
      |h t x v| < barrier (p - ξ) η M K ε t x v := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hξ).eventually (eventually_gt_atTop (D * 4 ^ ξ / (M * ε))))
  refine ⟨R, fun t ht x v hx => ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht.2.trans hT⟩
  have hr : R ≤ phaseRadius (x, v) := by
    apply hx.trans
    rw [Prod.norm_def]
    change max ‖x‖ ‖v‖ ≤ 1 + ‖x‖ + ‖v‖
    exact max_le (by linarith [norm_nonneg v]) (by linarith [norm_nonneg x])
  have hρ := zero_lt_one.trans_le (one_le_phaseRadius (x, v))
  have hd := (div_lt_iff₀ (mul_pos hM hε)).mp (hR _ hr)
  apply lt_of_lt_of_le _ (barrier_bounds hη hM.le hε.le hK hsmall ht' _ x v).1
  apply lt_of_mul_lt_mul_left _ (Real.rpow_pos_of_pos hρ ξ).le
  calc
    _ ≤ phaseRadius (x, v) ^ ξ * (D * W p t x v) :=
      mul_le_mul_of_nonneg_left (hb t ht x v) (by positivity)
    _ = D * (phaseRadius (x, v) ^ ξ * W p t x v) := by ring
    _ ≤ D * (4 ^ ξ * W (p - ξ) t x v) :=
      mul_le_mul_of_nonneg_left (phase_power_mul_W_le _ hξ.le ht' x v) hD
    _ < _ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hd (W_pos _ _ _ _)

/-- At a first contact the inequality is still valid everywhere on the
closed earlier slab. The sign is chosen at the attaining point. -/
theorem first_contact (hc : OnSlab h l r) (hcB : OnSlab B l r)
    (hi : ∀ x v, |h l x v| < B l x v)
    (htail : ∃ R : ℝ, ∀ t ∈ Icc l r, ∀ x v, R ≤ ‖(x, v)‖ → |h t x v| < B t x v)
    (hbad : ∃ t ∈ Icc l r, ∃ x v, B t x v ≤ |h t x v|) :
    ∃ t ∈ Ioc l r, ∃ x v ι, |ι| = (1 : ℝ) ∧ ι * h t x v = B t x v ∧
      ∀ u ∈ Icc l t, ∀ y w, |h u y w| ≤ B u y w := by
  obtain ⟨R, hR⟩ := htail
  let S := Icc l r ×ˢ closedBall (0 : Vel × Vel) R
  let d := fun z : ℝ × Vel × Vel => B z.1 z.2.1 z.2.2 - |h z.1 z.2.1 z.2.2|
  let D := S ∩ d ⁻¹' Iic 0
  have hmem (t : ℝ) (ht : t ∈ Icc l r) (x v : Vel) (h' : B t x v ≤ |h t x v|) :
      (t, x, v) ∈ D := by
    refine ⟨⟨ht, mem_closedBall_zero_iff.mpr ?_⟩, sub_nonpos.mpr h'⟩
    exact le_of_not_gt (fun hlt => h'.not_gt (hR t ht x v hlt.le))
  have hne : D.Nonempty := by
    obtain ⟨t, ht, x, v, h'⟩ := hbad
    exact ⟨_, hmem _ ht _ _ h'⟩
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hd : ContinuousOn d S :=
    (ContinuousOn.sub hcB (ContinuousOn.abs hc)).mono (prod_mono Subset.rfl (subset_univ _))
  have hD : IsCompact D := hS.of_isClosed_subset
    (hd.preimage_isClosed_of_isClosed hS.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨⟨t, x, v⟩, hz, hmin⟩ := hD.exists_isMinOn hne continuousOn_fst
  have ht : t ∈ Icc l r := hz.1.1
  have hle : B t x v ≤ |h t x v| := sub_nonpos.mp hz.2
  have hlt : l < t := ht.1.lt_of_ne (by rintro rfl; exact hle.not_gt (hi _ _))
  have hbefore (u : ℝ) (hu : u ∈ Ico l t) (y w : Vel) : |h u y w| < B u y w :=
    lt_of_not_ge fun hn => hu.2.not_ge (hmin (a := (u, y, w))
      (hmem u ⟨hu.1, hu.2.le.trans ht.2⟩ y w hn))
  have hfull (u : ℝ) (hu : u ∈ Icc l t) (y w : Vel) : |h u y w| ≤ B u y w := by
    rcases hu.2.eq_or_lt with e | hu'
    · subst u
      have hnh : 𝓝[<] t ≤ 𝓝[Icc l r] t := by
        rw [← nhdsWithin_Ico_eq_nhdsLT hlt]
        exact nhdsWithin_mono _ fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩
      apply le_of_tendsto_of_tendsto (((hc.time y w).abs t ht).tendsto.mono_left hnh)
        ((hcB.time y w t ht).tendsto.mono_left hnh)
      rw [← nhdsWithin_Ico_eq_nhdsLT hlt]
      exact eventually_mem_nhdsWithin.mono (fun u hu => (hbefore u hu y w).le)
    · exact (hbefore u ⟨hu.1, hu'⟩ y w).le
  have heq := le_antisymm (hfull t ⟨hlt.le, le_rfl⟩ x v) hle
  refine ⟨t, ⟨hlt, ht.2⟩, x, v, ?_⟩
  rcases le_total 0 (h t x v) with hpos | hneg
  · exact ⟨1, abs_one, by rw [one_mul, ← heq, abs_of_nonneg hpos], hfull⟩
  · exact ⟨-1, by simp, by rw [neg_one_mul, ← heq, abs_of_nonpos hneg], hfull⟩

end Boltzmann.Uniqueness
