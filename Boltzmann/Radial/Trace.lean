module

public import Boltzmann.Radial.Time
public import Boltzmann.Radial.Weak

/-!
# A trace with a prescribed singular derivative

This is the one-dimensional argument after `eq:blow` (1.4) in §2. The theorem
`trace_modulus` keeps the scale uniform over families of traces.
`memTimeSobolev_iff_of_rate` transfers the sharp integrability threshold
to weak Sobolev membership of the underlying observable. Its derivative
sequence may use arbitrary representatives at the endpoints.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Real MeasureTheory
open scoped Topology

private theorem memLp_reflection {q : ℝ} (hq : 0 < q) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ico 0 1)) :
    MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo 0 1)) ↔
      MemLp (fun u => g (1 - u)) (ENNReal.ofReal q) (volume.restrict (Ioo 0 1)) := by
  have hc : ContinuousOn (fun u => g (1 - u)) (Ioo 0 1) :=
    hg.comp' (by fun_prop) fun u hu =>
      ⟨sub_nonneg.mpr hu.2.le, sub_lt_self _ hu.1⟩
  have hq' := ENNReal.ofReal_ne_zero_iff.2 hq
  rw [← integrable_norm_rpow_iff
      ((hg.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo) hq'
      ENNReal.ofReal_ne_top,
    ← integrable_norm_rpow_iff (hc.aestronglyMeasurable measurableSet_Ioo) hq'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
  have h := IntervalIntegrable.comp_sub_left_iff (a := 0) (b := 1)
    (f := fun t => ‖g t‖ ^ q) 1
  rw [sub_zero, sub_self] at h
  change IntegrableOn (fun x => ‖g x‖ ^ q) (Ioo 0 1) ↔
    IntegrableOn (fun x => ‖g (1 - x)‖ ^ q) (Ioo 0 1)
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    ← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact h.symm.trans ⟨IntervalIntegrable.symm, IntervalIntegrable.symm⟩

/-- A trace continuous on `[0,1)` which has the signed rate at time one is
in `L^q(0,1)` precisely below the critical exponent. -/
theorem memLp_trace_iff_of_rate {a q c C : ℝ} {n : ℕ} {g : ℝ → ℝ}
    (ha : 0 ≤ a) (hq : 0 < q) (hc : 0 < c) (hC : 0 ≤ C)
    (hg : ContinuousOn g (Ico 0 1))
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      c * rate a n u ≤ -g (1 - u) ∧ -g (1 - u) ≤ C * rate a n u) :
    MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo 0 1)) ↔ q * a < 1 := by
  rw [memLp_reflection hq hg]
  have hm : ContinuousOn (fun u => g (1 - u)) (Ioc 0 1) :=
    hg.comp' (by fun_prop) fun u hu => ⟨sub_nonneg.mpr hu.2, sub_lt_self _ hu.1⟩
  obtain ⟨T, hT, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h.and (show ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one))
  have hT1 := (hsmall (right_mem_Ioc.mpr hT)).2.2
  have hsub : Ioo (0 : ℝ) T ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl hT1
  constructor
  · intro hi
    apply (memLp_rate_iff_Ioo ha hq hT hT1 n).mp
    have hi' := hi.mono_measure (Measure.restrict_mono hsub le_rfl)
    apply (hi'.const_mul (-c⁻¹)).mono' (measurable_rate a n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (rate_nonneg a n hu.1 (hsub hu).2.le)]
    have h₁ := (hsmall (Ioo_subset_Ioc_self hu)).1.1
    simpa only [neg_mul, mul_neg] using (le_inv_mul_iff₀ hc).2 h₁
  · intro hq'
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hm.mono (show Icc T 1 ⊆ Ioc 0 1 from fun _ hu => ⟨hT.trans_le hu.1, hu.2⟩))
    have hi := ((memLp_rate_iff ha hq n).2 hq').const_mul C
    apply (hi.add (memLp_const |B|)).mono'
      ((hm.mono Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h0 := rate_nonneg a n hu.1 hu.2.le
    change ‖g (1 - u)‖ ≤ C * rate a n u + |B|
    rcases le_total u T with hle | hge
    · obtain ⟨hl, hr⟩ := (hsmall ⟨hu.1, hle⟩).1
      have hneg := neg_nonneg.mp ((mul_nonneg hc.le h0).trans hl)
      rw [Real.norm_eq_abs, abs_of_nonpos hneg]
      exact hr.trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (hB u ⟨hge, hu.2.le⟩).trans ((le_abs_self B).trans
        (le_add_of_nonneg_left (mul_nonneg hC h0)))

/-- For a classical derivative sequence continuous at the initial endpoint, it
suffices to compare the highest derivative with the rate near the focus. -/
theorem memTimeSobolev_iff_of_rate {a q c C : ℝ} {n k : ℕ} {D : ℕ → ℝ → ℝ}
    (ha : 0 ≤ a) (hq : 1 ≤ q) (hc : 0 < c) (hC : 0 ≤ C)
    (hlow : ∀ i ≤ k, ContinuousOn (D i) (Icc 0 1))
    (hhigh : ContinuousOn (D (k + 1)) (Ico 0 1))
    (hd : ∀ i ≤ k, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (D i) (D (i + 1) t) t)
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), c * rate a n u ≤ -D (k + 1) (1 - u) ∧
      -D (k + 1) (1 - u) ≤ C * rate a n u) :
    MemTimeSobolev (k + 1) q (D 0) ↔ q * a < 1 := by
  have hcont (i : ℕ) (hi : i ≤ k + 1) : ContinuousOn (D i) (Ioo 0 1) := by
    rcases hi.eq_or_lt with rfl | hi
    · exact hhigh.mono Ioo_subset_Ico_self
    exact (hlow i (Nat.le_of_lt_succ hi)).mono Ioo_subset_Icc_self
  rw [memTimeSobolev_iff_memLp hq hcont (fun i hi => hd i (Nat.le_of_lt_succ hi))]
  have htop := memLp_trace_iff_of_rate ha (zero_lt_one.trans_le hq) hc hC hhigh h
  refine ⟨fun hD => htop.1 (hD _ le_rfl), ?_⟩
  intro hq' i hi
  rcases hi.eq_or_lt with rfl | hi
  · exact htop.2 hq'
  have hl := hlow i (Nat.le_of_lt_succ hi)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  apply MemLp.of_bound ((hl.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => hM t (Ioo_subset_Icc_self ht)

private theorem increment_bounds {a u c C : ℝ} {n : ℕ} {F G : ℝ → ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hu : 0 < u) (hu1 : u < 1) (hc : 0 ≤ c)
    (hF : ContinuousOn F (Ioc 0 1)) (hG : ContinuousOn G (Ioo 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (G t) t)
    (h : ∀ x ∈ Ioc (0 : ℝ) u, c * rate a n x ≤ -G (1 - x) ∧
      -G (1 - x) ≤ C * rate a n x) :
    c * (∫ x in Ioc 0 u, rate a n x) ≤ F (1 - u) - F 1 ∧
    F (1 - u) - F 1 ≤ C * (∫ x in Ioc 0 u, rate a n x) := by
  have hs : MapsTo (fun x : ℝ => 1 - x) (Ioc 0 u) (Ioo 0 1) :=
    fun x hx => ⟨sub_pos.mpr (hx.2.trans_lt hu1), sub_lt_self _ hx.1⟩
  have hf : ContinuousOn (fun x => F (1 - x)) (Icc 0 u) :=
    hF.comp' (by fun_prop) fun x hx =>
      ⟨sub_pos.mpr (hx.2.trans_lt hu1), sub_le_self _ hx.1⟩
  have hg : ContinuousOn (fun x => -G (1 - x)) (Ioc 0 u) :=
    (hG.comp' (by fun_prop) hs).neg
  have hr := (integrableOn_rate ha ha1 n).mono_set (Ioc_subset_Ioc_right hu1.le)
  have hi : IntegrableOn (fun x => -G (1 - x)) (Ioc 0 u) := by
    apply (hr.const_mul C).mono' (hg.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h0 := mul_nonneg hc (rate_nonneg a n hx.1 (hx.2.trans hu1.le))
    rw [Real.norm_of_nonneg (h0.trans (h x hx).1)]
    exact (h x hx).2
  have hd' (x : ℝ) (hx : x ∈ Ioo 0 u) :
      HasDerivAt (fun y => F (1 - y)) (-G (1 - x)) x := by
    have he := hd _ (hs (Ioo_subset_Ioc_self hx))
    simpa only [Function.comp_def, id_eq, mul_neg_one] using
      he.comp x ((hasDerivAt_id x).const_sub 1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x => F (1 - x)) (f' := fun x => -G (1 - x)) hu.le hf hd'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).2 hi)
  rw [intervalIntegral.integral_of_le hu.le, sub_zero] at he
  rw [← he, ← integral_const_mul, ← integral_const_mul]
  exact ⟨setIntegral_mono_on (hr.const_mul c) hi measurableSet_Ioc (fun x hx => (h x hx).1),
    setIntegral_mono_on hi (hr.const_mul C) measurableSet_Ioc (fun x hx => (h x hx).2)⟩

/-- Uniform version of the modulus of continuity after `eq:radial`. All traces
obeying the displayed derivative bounds on `(0,u]` share the same primitive
constant and neighbourhood of zero. -/
theorem trace_modulus {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ {F G : ℝ → ℝ} {c C : ℝ},
      0 ≤ c → 0 ≤ C → ContinuousOn F (Ioc 0 1) → ContinuousOn G (Ioo 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (G t) t) →
      (∀ x ∈ Ioc (0 : ℝ) u, c * rate a n x ≤ -G (1 - x) ∧ -G (1 - x) ≤ C * rate a n x) →
      c * (u * rate a n u) ≤ F (1 - u) - F 1 ∧
      F (1 - u) - F 1 ≤ C * D * (u * rate a n u) := by
  obtain ⟨D, hD, h⟩ := integral_rate_comparison ha ha1 n
  refine ⟨D, hD, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h] with u hu h'
  intro F G c C hc hC hF hG hd hcomp
  obtain ⟨hl, hr⟩ := increment_bounds ha ha1 hu.1 hu.2 hc hF hG hd hcomp
  rw [mul_assoc C]
  exact ⟨(mul_le_mul_of_nonneg_left h'.1 hc).trans hl,
    hr.trans (mul_le_mul_of_nonneg_left h'.2 hC)⟩

end Boltzmann
