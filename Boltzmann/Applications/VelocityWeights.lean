module

public import Boltzmann.MainTheorem
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Polynomial velocity weights uniform in position

In the discussion of previous results in §1 the datum (1.2) (`eq:data`)
has only a finite order of decay uniformly in x. We compute the exact
threshold and use (1.3) (`eq:approx`) to bound the time integral of the
weighted supremum for the solution of Theorem 1 (`theo:main`). The proof
uses the spatial maximum of the transported profile. It also gives the
same sharp threshold on every time slice for sufficiently small amplitude.

* `datum_velocitySup_lt_top_iff` identifies the threshold q ≤ p.
* `velocitySup_eq_eLpNorm` identifies the pointwise and essential suprema.
* `FocusingSolution.velocity_weight` gives the uniform and integrated
  estimates for the exponent 3 + γ.
* `focusing_velocity_weights` gives these properties for a common family.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory Geometry
open scoped ENNReal

/-- The supremum of the absolute value weighted by V^q over all phase
points. The extended codomain records unboundedness by infinity. -/
def velocitySup (q : ℝ) (g : Vel → Vel → ℝ) : ℝ≥0∞ :=
  ⨆ z : Vel × Vel, ‖bracket z.2 ^ q * g z.1 z.2‖ₑ

variable {p q γ s ε δ c C t : ℝ} {N : Bool} {L : AngularLaw s N}
  {A : ℕ → ℝ} {f : Gas} {g : Vel → Vel → ℝ}

/-- On a continuous phase slice, the supremum agrees with the L∞
seminorm for Lebesgue measure, even when both are infinite. -/
theorem velocitySup_eq_eLpNorm (q : ℝ) (hg : Continuous (fun z : Vel × Vel => g z.1 z.2)) :
    velocitySup q g =
      eLpNorm (fun z : Vel × Vel => bracket z.2 ^ q * g z.1 z.2) ∞ volume := by
  let F := fun z : Vel × Vel => bracket z.2 ^ q * g z.1 z.2
  have hc : Continuous F := ((bracket_contDiff.continuous.comp continuous_snd).rpow_const
    (fun _ => Or.inl (bracket_pos _).ne')).mul hg
  rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
  refine le_antisymm (iSup_le fun z => ?_) essSup_le_iSup
  have he : (fun x => min ‖F x‖ₑ (eLpNormEssSup F volume)) =ᵐ[volume] fun x => ‖F x‖ₑ :=
    (eNorm_ae_le_eLpNormEssSup F volume).mono fun _ hx => min_eq_left hx
  exact min_eq_left_iff.mp (congrFun
    (Measure.eq_of_ae_eq he (hc.eNorm.min continuous_const) hc.eNorm) z)

private theorem velocity_power_mul (p q C : ℝ) (v : Vel) :
    bracket v ^ q * (C * bracket v ^ (-p)) = C * bracket v ^ (q-p) := by
  rw [mul_left_comm, sub_eq_add_neg, Real.rpow_add (bracket_pos v)]

/-- A uniform pointwise decay bound gives all weights through p. -/
theorem velocitySup_le (hq : q ≤ p) (hg : ∀ x v, |g x v| ≤ C * bracket v ^ (-p)) :
    velocitySup q g ≤ ENNReal.ofReal C := by
  apply iSup_le
  rintro ⟨x,v⟩
  have hv := bracket_pos v
  have hC := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hg x v))
    (Real.rpow_pos_of_pos hv _)
  rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv _)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left (hg x v) (Real.rpow_pos_of_pos hv q).le).trans
  rw [velocity_power_mul]
  exact mul_le_of_le_one_right hC
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (sub_nonpos.mpr hq))

/-- Lower bounds at a position depending on v suffice to rule out all
larger weights. No common position need realise the lower bound. -/
theorem velocitySup_eq_top (hq : p < q) (hc : 0 < c)
    (hg : ∀ v, ∃ x, c * bracket v ^ (-p) ≤ |g x v|) : velocitySup q g = ∞ := by
  by_contra h
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hq)).eventually
      (eventually_gt_atTop ((velocitySup q g).toReal / c)))
  let v := R • coord 0
  have hR' : R ≤ bracket v := by
    apply le_trans _ (norm_le_bracket v)
    simpa only [v, norm_smul, norm_coord, mul_one, Real.norm_eq_abs] using le_abs_self R
  obtain ⟨x,hx⟩ := hg v
  have hv := Real.rpow_pos_of_pos (bracket_pos v) q
  have hi : ‖bracket v ^ q * g x v‖ₑ ≤ velocitySup q g :=
    le_iSup (fun z : Vel × Vel => ‖bracket z.2 ^ q * g z.1 z.2‖ₑ) (x,v)
  rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos hv,
    ENNReal.ofReal_le_iff_le_toReal h] at hi
  have hu := (mul_le_mul_of_nonneg_left hx hv.le).trans hi
  rw [velocity_power_mul] at hu
  exact (not_lt_of_ge hu) ((div_lt_iff₀' hc).mp (hR _ hR'))

/-- The sharp threshold for the free evolution, at every time.
The lower bound uses the location of the spatial maximum in (1.2). -/
theorem free_velocitySup_lt_top_iff (p q : ℝ) (hε : 0 < ε) (t : ℝ) :
    velocitySup q (free p ε t) < ∞ ↔ q ≤ p := by
  constructor
  · intro h
    by_contra! hq
    apply h.ne (velocitySup_eq_top hq hε ?_)
    intro v
    obtain ⟨x,hx⟩ := (free_spatial_max p hε.le t v).1
    exact ⟨x,(peak_bounds p hε.le v).1.trans (hx ▸ le_abs_self _)⟩
  · intro hq
    refine (velocitySup_le (C := ε * Real.exp (tilt p ^ 2 / 4)) hq ?_).trans_lt
      ENNReal.ofReal_lt_top
    intro x v
    rw [abs_of_pos (free_pos p hε t x v), mul_right_comm ε]
    exact ((free_spatial_max p hε.le t v).2 (mem_range_self x)).trans
      (peak_bounds p hε.le v).2

/-- The datum in (1.2) has exactly order p of polynomial velocity
decay uniformly in position. The endpoint q = p is included. -/
theorem datum_velocitySup_lt_top_iff (p q : ℝ) (hε : 0 < ε) :
    velocitySup q (datum p ε) < ∞ ↔ q ≤ p :=
  free_velocitySup_lt_top_iff p q hε 0

/-- Pointwise continuity in time gives a measurable supremum over all
phase points. Lower semicontinuity handles the uncountable index set. -/
theorem velocitySup_aemeasurable (q : ℝ)
    (hf : ∀ x v, ContinuousOn (fun t => f t x v) (Icc 0 2)) :
    AEMeasurable (fun t => velocitySup q (f t)) (volume.restrict (Icc (0 : ℝ) 2)) := by
  have hs : LowerSemicontinuousOn (fun t => velocitySup q (f t)) (Icc 0 2) := by
    apply lowerSemicontinuousOn_iSup
    intro z
    exact ((continuousOn_const.mul (hf z.1 z.2)).eNorm).lowerSemicontinuousOn
  exact aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    (lowerSemicontinuous_restrict_iff.mpr hs).measurable

private theorem velocity_bound_of_W {a : ℝ} {x v : Vel} (hp : 5 < p)
    (h : |a| ≤ C * W p t x v) : |a| ≤ C * bracket v ^ (-p) := by
  have hC := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (W_pos _ _ _ _)
  apply h.trans
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (Real.rpow_pos_of_pos (bracket_pos v) _).le
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _)
      (show -m p ≤ 0 by unfold m; linarith))) hC

namespace FocusingSolution

/-- The two order-zero estimates in (1.3) after discarding the spatial
weight. Each bound is uniform on the full slab. -/
theorem velocity_bounds (hf : FocusingSolution p γ s L ε δ c C A f)
    (hp : 5 < p) (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    |f t x v| ≤ A 0 * ε * bracket v ^ (-p) ∧
    |f t x v - free p ε t x v| ≤ A 0 * ε ^ 2 * bracket v ^ (-p) := by
  have h := hf.approximation.bounds hε (Nat.zero_le _) 0 ht x v
  simp only [slabD_zero, norm_phaseD_zero, Pi.sub_apply, pow_zero, mul_one] at h
  exact ⟨velocity_bound_of_W hp h.1, velocity_bound_of_W hp h.2⟩

/-- The sharp threshold persists on every time slice once the error
coefficient in (1.3) is smaller than the leading amplitude. -/
theorem velocitySup_lt_top_iff (hf : FocusingSolution p γ s L ε δ c C A f)
    (hp : 5 < p) (hε : 0 < ε) (hsmall : A 0 * ε < 1)
    (ht : t ∈ Icc (0 : ℝ) 2) (q : ℝ) :
    velocitySup q (f t) < ∞ ↔ q ≤ p := by
  constructor
  · intro h
    by_contra! hq
    have hc : 0 < (1 - A 0 * ε) * ε := mul_pos (sub_pos.mpr hsmall) hε
    apply h.ne (velocitySup_eq_top hq hc ?_)
    intro v
    obtain ⟨x,hx⟩ := (free_spatial_max p hε.le t v).1
    refine ⟨x,?_⟩
    have he := (abs_le.mp (hf.velocity_bounds hp hε ht x v).2).1
    have hlow : ε * bracket v ^ (-p) ≤ free p ε t x v :=
      (peak_bounds p hε.le v).1.trans_eq hx.symm
    linarith only [he, hlow, le_abs_self (f t x v)]
  · intro hq
    exact (velocitySup_le hq (fun x v => (hf.velocity_bounds hp hε ht x v).1)).trans_lt
      ENNReal.ofReal_lt_top

/-- For every q ≤ p the weighted supremum is bounded at all times,
including time one, and its time integral is at most 2 A₀ ε. -/
theorem velocitySup_bound (hf : FocusingSolution p γ s L ε δ c C A f)
    (hp : 5 < p) (hε : 0 < ε) (hq : q ≤ p) :
    (∀ t ∈ Icc (0 : ℝ) 2, velocitySup q (f t) ≤ ENNReal.ofReal (A 0 * ε)) ∧
    IntegralBound (fun t => (velocitySup q (f t)).toReal)
      (2 * (A 0 * ε)) (volume.restrict (Icc (0 : ℝ) 2)) := by
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      velocitySup q (f t) ≤ ENNReal.ofReal (A 0 * ε) :=
    velocitySup_le hq (fun x v => (hf.velocity_bounds hp hε ht x v).1)
  have hA : 0 ≤ A 0 * ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans
    (hf.velocity_bounds hp hε (t := 0) (by norm_num) 0 0).1) (Real.rpow_pos_of_pos
      (bracket_pos _) _)
  have hle : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
      (velocitySup q (f t)).toReal ≤ A 0 * ε := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb t ht)).trans_eq
      (ENNReal.toReal_ofReal hA)
  have hm := velocitySup_aemeasurable (f := f) q
    (fun x v => (hf.regular.time x v).continuousOn)
  have hi : IntegrableOn (fun _ => A 0 * ε) (Icc (0 : ℝ) 2) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hg : IntegrableOn (fun t => (velocitySup q (f t)).toReal) (Icc (0 : ℝ) 2) :=
    hi.mono' hm.ennreal_toReal.aestronglyMeasurable (hle.mono fun t ht => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ht)
  refine ⟨hb,hg,(integral_mono_ae hg hi hle).trans_eq ?_⟩
  rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left (by norm_num), smul_eq_mul]

/-- The weight in the previous-results discussion of §1. Since
3 + γ ≤ 4 < p, no additional amplitude restriction is needed. -/
theorem velocity_weight (hf : FocusingSolution p γ s L ε δ c C A f)
    (hp : Parameters p γ s N) (hε : 0 < ε) :
    (∀ t ∈ Icc (0 : ℝ) 2, velocitySup (3 + γ) (f t) ≤ ENNReal.ofReal (A 0 * ε)) ∧
    IntegralBound (fun t => (velocitySup (3 + γ) (f t)).toReal)
      (2 * (A 0 * ε)) (volume.restrict (Icc (0 : ℝ) 2)) :=
  hf.velocitySup_bound hp.p_gt hε (by linarith [hp.γ_le, hp.p_gt])

end FocusingSolution

/-- The essential supremum in the L∞ formulation coincides with the
pointwise one on every time slice of our solution. -/
theorem FocusingSolution.velocitySup_eq (hf : FocusingSolution p γ s L ε δ c C A f)
    (ht : t ∈ Icc (0 : ℝ) 2) (q : ℝ) :
    velocitySup q (f t) =
      eLpNorm (fun z : Vel × Vel => bracket z.2 ^ q * f t z.1 z.2) ∞ volume := by
  apply velocitySup_eq_eLpNorm
  simpa only [slabD_zero] using (hf.regular.phase 0 (Nat.zero_le _) t ht).continuous

/-- A family of actual solutions satisfying the integral bound from the
§1 discussion and retaining exactly the polynomial decay order of the
datum, uniformly in time. For the lower estimate we further restrict the
amplitude once, independently of the weight exponent. -/
theorem focusing_velocity_weights (hp : Parameters p γ s N) (L : AngularLaw s N) :
    ∃ ε₀ δ c C : ℝ, ∃ A : ℕ → ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
      (∀ j, 0 < A j) ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ f : Gas,
        FocusingSolution p γ s L ε δ c C A f ∧ Additional p γ s L ε f ∧
        (∀ t ∈ Icc (0 : ℝ) 2, ∀ q : ℝ, velocitySup q (f t) < ∞ ↔ q ≤ p) ∧
        (∀ t ∈ Icc (0 : ℝ) 2, velocitySup (3 + γ) (f t) ≤ ENNReal.ofReal (A 0 * ε)) ∧
        IntegralBound (fun t => (velocitySup (3 + γ) (f t)).toReal)
          (2 * (A 0 * ε)) (volume.restrict (Icc (0 : ℝ) 2)) := by
  obtain ⟨ε₀, δ, c, C, A, hε₀, hδ, hc, hC, hA, h⟩ := focusingWithUniqueness_holds hp L
  have hA₀ := hA 0
  refine ⟨min ε₀ (1 / (2 * A 0)), δ, c, C, A, by positivity, hδ, hc, hC, hA, ?_⟩
  intro ε hε
  obtain ⟨_, f, hf, ha⟩ := h ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have hsmall : A 0 * ε < 1 := by
    have hs := (le_div_iff₀' (by positivity : 0 < 2 * A 0)).mp
      (hε.2.trans (min_le_right _ _))
    linarith
  exact ⟨f, hf, ha, fun _ ht => hf.velocitySup_lt_top_iff hp.p_gt hε.1 hsmall ht,
    hf.velocity_weight hp hε.1⟩

end Boltzmann
