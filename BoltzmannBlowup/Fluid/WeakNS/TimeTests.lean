module

public import BoltzmannBlowup.Fluid.WeakNS.Basic

/-!
# Compact time tests inside a regular slab

We separate continuous functions on closed intervals by tests supported
in the interior. For the time derivative in `eq:NS`, a compact interior
test of integral zero has a primitive which is again such a test.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.WeakNS

/-- Smooth time test supported strictly between the two endpoints. -/
structure TimeTest (S : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- Ordinary smoothness on the line. -/
  smooth : ContDiff ℝ ∞ φ
  /-- Compact support. -/
  compact : HasCompactSupport φ
  /-- Support lies in the open time interval. -/
  inside : tsupport φ ⊆ Ioo 0 S

variable {S t : ℝ} {f φ ψ : ℝ → ℝ}

/-- A nonzero test value occurs only in the interior. -/
theorem TimeTest.mem (h : TimeTest S φ) (ht : φ t ≠ 0) : t ∈ Ioo 0 S :=
  h.inside (subset_closure (Function.mem_support.mpr ht))

/-- Linear combinations preserve the temporal test space. -/
theorem TimeTest.sub_mul (h : TimeTest S φ) (hψ : TimeTest S ψ) (c : ℝ) :
    TimeTest S (fun t => φ t - c * ψ t) :=
  ⟨h.smooth.sub (contDiff_const.mul hψ.smooth), h.compact.sub hψ.compact.mul_left,
    (tsupport_sub φ (fun t => c * ψ t)).trans (union_subset h.inside
      (tsupport_mul_subset_right.trans hψ.inside))⟩

/-- Testing on the open interval determines the endpoints by continuity. -/
theorem time_zero (hS : 0 < S) (hf : ContinuousOn f (Icc 0 S))
    (hz : ∀ φ, TimeTest S φ → (∫ t in Icc 0 S, φ t * f t) = 0) :
    EqOn f 0 (Icc 0 S) := by
  refine Measure.eqOn_Icc_of_ae_eq volume hS.ne ?_ hf continuousOn_const
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hf.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) ?_
  intro φ hs hk hi
  have hφ : TimeTest S φ := ⟨hs,hk,hi⟩
  have he := hz φ hφ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)] at he
  · exact he
  have h : φ t = 0 := by
    by_contra h
    exact ht (Ioo_subset_Icc_self (hφ.mem h))
  rw [h,zero_mul]

private theorem test_bounds (hS : 0 < S) (h : TimeTest S φ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b < S ∧ Function.support φ ⊆ Icc a b := by
  let K := insert (S/2) (tsupport φ)
  have hc : IsCompact K := h.compact.isCompact.insert _
  have hk : K ⊆ Ioo 0 S := insert_subset ⟨half_pos hS,half_lt_self hS⟩ h.inside
  have hne : K.Nonempty := ⟨_,mem_insert _ _⟩
  obtain ⟨a,ha,h₁⟩ := hc.exists_isMinOn hne continuousOn_id
  obtain ⟨b,hb,h₂⟩ := hc.exists_isMaxOn hne continuousOn_id
  refine ⟨a,b,(hk ha).1,(hk hb).1,(hk hb).2,fun t ht => ?_⟩
  have ht' : t ∈ K := mem_insert_of_mem _ (subset_closure ht)
  exact ⟨h₁ ht',h₂ ht'⟩

/-- A smooth interior test with zero integral is the derivative of
another smooth interior test. -/
theorem TimeTest.primitive (hS : 0 < S) (h : TimeTest S φ)
    (hz : (∫ t in Icc 0 S, φ t) = 0) : ∃ ψ, TimeTest S ψ ∧ deriv ψ = φ := by
  let ψ := fun t => ∫ r in (0:ℝ)..t, φ r
  have hc := h.smooth.continuous
  have hd (t) : HasDerivAt ψ (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : deriv ψ = φ := funext fun t => (hd t).deriv
  have hs : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,he.symm ▸ h.smooth⟩
  obtain ⟨a,b,ha,hb,hb',hk⟩ := test_bounds hS h
  have hz' : (∫ t, φ t) = 0 := by
    rw [← hz]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      Function.notMem_support.mp fun hs' => ht (Ioo_subset_Icc_self (h.mem hs'))
  have hm : Function.support ψ ⊆ Icc a b := by
    intro t ht
    have hn := Function.mem_support.mp ht
    change (∫ r in (0:ℝ)..t, φ r) ≠ 0 at hn
    constructor
    · by_contra! hlt
      apply hn
      rcases le_total 0 t with ht'|ht'
      · rw [intervalIntegral.integral_of_le ht']
        exact setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
          Function.notMem_support.mp fun hr' => (hr.2.trans_lt hlt).not_ge (hk hr').1
      rw [intervalIntegral.integral_of_ge ht',neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
        Function.notMem_support.mp fun hr' => (hr.2.trans_lt ha).not_ge (hk hr').1
    · by_contra! hlt
      apply hn
      rw [intervalIntegral.integral_of_le (hb.trans hlt).le]
      refine Eq.trans ?_ hz'
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr =>
        Function.notMem_support.mp fun hr' => hr ⟨(h.mem hr').1,(hk hr').2.trans hlt.le⟩
  exact ⟨ψ,⟨hs,HasCompactSupport.of_support_subset_isCompact isCompact_Icc hm,
    (closure_minimal hm isClosed_Icc).trans (Icc_subset_Ioo ha hb')⟩,he⟩

end BoltzmannBlowup.Fluid.WeakNS
