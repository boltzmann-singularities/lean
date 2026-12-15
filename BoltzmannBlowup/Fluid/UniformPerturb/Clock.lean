module

public import BoltzmannBlowup.Fluid.UniformPerturb.LocalGain

/-!
# Comparison with a velocity-dependent time coefficient

In the comparison for `eq:control` we allow a second time coefficient
whose integral at each velocity is small, without taking its supremum
in velocity. One quarter of the exponential bound absorbs this term
and one quarter absorbs the original integrable coefficient.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}


namespace Fast

variable {K P L t : ℝ} {x y v : Vel}

variable {E : ℝ} {W S : Gas}

private theorem ordinary_integral (hT : 0 ≤ T) (ht : 0 ≤ t) (hP : 0 ≤ P) (hC : 0 ≤ C) :
    IntegralBound (volume.restrict (Icc 0 t))
      (fun s => P*C * timeWeight T s * clock T (4*P*C) s)
      (clock T (4*P*C) t / 4) := by
  let L := 4*P*C
  have hi : IntegrableOn (fun s => L*timeWeight T s * clock T L s) (Icc 0 t) :=
    IntegrableOn.mul_continuousOn ((integrableOn_timeWeight T 0 t).const_mul L)
      (clock_continuous ht _ _) isCompact_Icc
  have hb : IntegralBound (volume.restrict (Icc 0 t))
      (fun s => L*timeWeight T s * clock T L s) (clock T L t) := by
    refine IntegralBound.of_nonneg (fun s => mul_nonneg
      (mul_nonneg (by unfold L; positivity) (timeWeight_nonneg ..)) (clock_pos ..).le) hi ?_
    rw [clock_integral hT ht]
    exact sub_le_self _ zero_le_one
  rw [div_eq_inv_mul]
  refine hb.dom (by positivity) fun s => ?_
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (timeWeight_nonneg ..)) (clock_pos ..).le)]
  unfold L
  exact le_of_eq (by ring)

/-- A bound on the time integral of the full coefficient applied to
the exponential comparison function, with v fixed. -/
theorem budget (hT : 0 ≤ T) (ht : 0 ≤ t) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hK : 1 ≤ K) (hsmall : 4*P*A*E ≤ K)
    (he : IntegralBound volume (fun s => rate ε T s v) E) :
    IntegralBound (volume.restrict (Icc 0 t))
      (fun s => P * factor ε T K A C s v * clock T (4*P*C) s)
      (clock T (4*P*C) t / 2) := by
  have hK' := zero_lt_one.trans_le hK
  let L := 4*P*C
  have hL : 0 ≤ L := by unfold L; positivity
  have hz := clock_pos T L t
  have hf := (he.restrict (Icc 0 t)).const_mul
    (show 0 ≤ P*(A/K)*clock T L t by positivity)
  have hs : P*(A/K)*E ≤ 1/4 := by
    rw [mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ hK']
    linarith only [hsmall]
  have hb := hf.enlarge (B := clock T L t / 4) (by
    linarith only [mul_le_mul_of_nonneg_right hs hz.le])
  have hm : Measurable (fun s => P*(A/K)*clock T L t * rate ε T s v) := by
    unfold rate
    fun_prop
  have hg := hb.add (ordinary_integral hT ht hP hC) hm
  rw [show clock T (4*P*C) t / 2 = clock T L t / 4 + clock T (4*P*C) t / 4 by unfold L; ring]
  refine hg.mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hP
    (factor_nonneg hK'.le hA hC ..)) (clock_pos ..).le)]
  refine le_trans ?_ (le_abs_self _)
  have hw := mul_le_mul_of_nonneg_left (clock_mono hL T hs'.2)
    (mul_nonneg (show 0 ≤ P*(A/K) by positivity) (rate_nonneg ε T s v))
  unfold L at *
  unfold factor
  linarith only [hw]

/-- Integral equation with the coefficient of the refined comparison. -/
structure Relation (ε T U K A C D : ℝ) (W F S : Gas) : Prop where
  /-- Free transport followed by integration of the source. -/
  flow : Evolution ε U F S
  /-- Initial comparison. -/
  initial : ∀ x v, |F 0 x v| ≤ D * W 0 x v
  /-- Source estimate. -/
  source : ∀ s ∈ regularTimes T U, ∀ x, ∀ b ≥ 0, (∀ u, |F s x u| ≤ b * W s x u) →
    ∀ v, |S s x v| ≤ b * factor ε T K A C s v * W s x v

private theorem step (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hK : 1 ≤ K)
    (hsmall : 4*P*A*E ≤ K) (he : ∀ v, IntegralBound volume (fun s => rate ε T s v) E)
    (hw : FlightWeight ε U P W) (h : Relation ε T U K A C D W F S)
    (ha : 0 ≤ a) (hb : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ a * clock T (4*P*C) t * W t x v) :
    ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ (D*P+a/2) * clock T (4*P*C) t * W t x v := by
  intro t ht x v
  let L := 4*P*C
  have hP := hw.const_pos
  have hL : 0 ≤ L := by unfold L; positivity
  have ht' := hw.nonneg t ht x v
  have hs : |transportIntegral ε S t x v| ≤ a * W t x v * (clock T L t / 2) := by
    refine ((budget hT ht.1 hP.le hC hA hK hsmall (he v)).const_mul
      (mul_nonneg ha ht') |>.mono_ae ?_).abs_le
    filter_upwards [ae_regularTimes T t] with s hu
    have hu' : s ∈ regularTimes T U := ⟨Icc_subset_Icc le_rfl ht.2 hu.1,hu.2⟩
    have hv := h.source s hu' (freeX ε (s-t) x v) _
      (mul_nonneg ha (clock_pos ..).le) (hb s hu'.1 _) v
    refine hv.trans (le_trans ?_ (le_abs_self _))
    refine (mul_le_mul_of_nonneg_left (hw.compare _ ht _ hu.1 x v)
      (mul_nonneg (mul_nonneg ha (clock_pos ..).le)
        (factor_nonneg (zero_le_one.trans hK) hA hC ..))).trans_eq ?_
    ring
  have hi := hw.compare _ ht 0 ⟨le_rfl,ht.1⟩ x v
  rw [zero_sub] at hi
  have hu := (h.initial _ _).trans (mul_le_mul_of_nonneg_left hi hD)
  have heq : F t x v = F 0 (freeX ε (-t) x v) v + transportIntegral ε S t x v := by
    simpa only [freeX_add, add_neg_cancel, freeX_zero, transportIntegral, sub_eq_add_neg]
      using h.flow.mild t ht (freeX ε (-t) x v) v
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add hu hs).trans ?_)
  have h₁ := le_mul_of_one_le_right (show 0 ≤ D*P*W t x v by positivity) (clock_one hL T t)
  unfold L at *
  linarith only [h₁]

/-- A finite preliminary bound is enough. Iterating the comparison
removes it, leaving only the initial data and the fixed clock. -/
theorem Relation.bound (h : Relation ε T U K A C D W F S)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hK : 1 ≤ K)
    (hsmall : 4*P*A*E ≤ K) (he : ∀ v, IntegralBound volume (fun s => rate ε T s v) E)
    (hw : FlightWeight ε U P W) (hf : ∃ M ≥ 0, Control U W F M) :
    Control U W F (2*(D*P)*clock T (4*P*C) U) := by
  obtain ⟨M,hM,hm⟩ := hf
  have hP := hw.const_pos
  have hr : 0 ≤ 4*P*C := by positivity
  have hi (n : ℕ) : ∀ t ∈ Icc 0 U, ∀ x v,
      |F t x v| ≤ (2*(D*P)+M*(1/2)^n) * clock T (4*P*C) t * W t x v := by
    induction n with
    | zero =>
      intro t ht x v
      rw [pow_zero,mul_one]
      exact (hm t ht x v).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (by positivity : 0 ≤ 2*(D*P))).trans
          (le_mul_of_one_le_right (by positivity) (clock_one hr _ _))) (hw.nonneg _ ht ..))
    | succ n ih =>
      have hh := step hT hC hD hA hK hsmall he hw h
        (a := 2*(D*P)+M*(1/2)^n) (by positivity) ih
      rwa [show 2*(D*P)+M*(1/2)^(n+1) = D*P+(2*(D*P)+M*(1/2)^n)/2 by rw [pow_succ];ring]
  intro t ht x v
  have hn : Tendsto (fun n : ℕ => (2*(D*P)+M*(1/2)^n) * clock T (4*P*C) t * W t x v)
      atTop (𝓝 (2*(D*P)*clock T (4*P*C) t * W t x v)) := by
    have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    simpa using ((((h₀.const_mul M).const_add (2*(D*P))).mul_const
      (clock T (4*P*C) t)).mul_const (W t x v))
  exact (ge_of_tendsto hn (.of_forall (fun n => hi n t ht x v))).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (clock_mono hr T ht.2) (by positivity)) (hw.nonneg _ ht ..))

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
