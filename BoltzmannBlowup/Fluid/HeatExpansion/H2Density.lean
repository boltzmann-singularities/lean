module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Correlation
public import BoltzmannBlowup.Fluid.HeatExpansion.H2

/-!
# Density of the tensor core and the weak H² collision inequality

For the §2 product estimate (`sec:regular`, `eq:approx`), the closure of
the classical derivative graph is exactly the weak derivative graph.
Orthogonality of an arbitrary weak derivative graph to the annihilator
of the core follows by testing its continuous correlation in phase space.
`represents_iff` and `weak_collision_bound` impose no approximability
hypothesis on the weak H² inputs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

variable {U V : Data} {f g : Phase → ℝ}

private theorem tensor_ext {K : Phase → ℝ} (hc : Continuous K) {B : ℝ}
    (hb : ∀ y, ‖K y‖ ≤ B)
    (hh : ∀ u q, Test u → Test q → (∫ y, K y * tensor u q y ∂phaseVolume) = 0) :
    K = 0 := by
  have he (q : Vel → ℝ) (hq : Test q) :
      (fun x : Vel => ∫ v, K (x,v) * q v) = 0 := by
    have ht : Continuous (fun x : Vel => ∫ v, K (x,v) * q v) := by
      refine continuous_of_dominated (F := fun x v => K (x,v) * q v) ?_ ?_
        (hq.int.norm.const_mul B) ?_
      · exact fun x => ((hc.comp (continuous_const.prodMk continuous_id)).mul
          hq.smooth.continuous).aestronglyMeasurable
      · exact fun x => ae_of_all _ fun v => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
      · exact ae_of_all _ fun v => (hc.comp (continuous_id.prodMk continuous_const)).mul
          continuous_const
    apply pair_ext ht (show Continuous (0 : Vel → ℝ) from continuous_const)
    intro u hu
    have hi : Integrable (fun y => K y * tensor u q y) phaseVolume :=
      (hc.mul (tensor_probe hu hq).smooth.continuous).integrable_of_hasCompactSupport
        (tensor_probe hu hq).compact.mul_left
    have hz := hh u q hu hq
    rw [integral_prod _ hi] at hz
    simp only [pair,Pi.zero_apply,zero_mul,integral_zero,← integral_mul_const]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x =>
      integral_congr_ae (ae_of_all _ fun v => ?_))) hz
    simp only [tensor]
    ring
  funext ⟨x,v⟩
  have hv : (fun w => K (x,w)) = 0 := by
    apply pair_ext (hc.comp (continuous_const.prodMk continuous_id))
      (show Continuous (0 : Vel → ℝ) from continuous_const)
    intro q hq
    simpa only [pair,Function.comp_def,id_eq,Pi.zero_apply,zero_mul,integral_zero] using
      congrFun (he q hq) x
  exact congrFun hv v

private theorem paired (hu : WeakData U) (hv : V ∈ graphRangeᗮ) {u q : Vel → ℝ}
    (h : Test u) (hq : Test q) :
    (∫ y, (∑ l : Index, cross (U l) (V l) y) * tensor u q y ∂phaseVolume) = 0 := by
  have hi (l : Index) (_ : l ∈ Finset.univ) :
      Integrable (fun y => cross (U l) (V l) y * tensor u q y) phaseVolume :=
    ((cross_continuous _ _).mul (tensor_probe h hq).smooth.continuous).integrable_of_hasCompactSupport
      (tensor_probe h hq).compact.mul_left
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ hi]
  let J (l : Index) (z : Phase) := U base z *
    (∫ y, tensor (xDeriv l.val u) q (y-z) * V l y ∂phaseVolume)
  have hj (l : Index) (_ : l ∈ Finset.univ) : Integrable (J l) phaseVolume :=
    (cross_test (U base) (V l) (tensor_probe (test_jet h l.val) hq)).2.2
  have he (l : Index) :
      (∫ y, cross (U l) (V l) y * tensor u q y ∂phaseVolume) =
        ∫ z, J l z ∂phaseVolume := by
    rw [(cross_test _ _ (tensor_probe h hq)).1]
    simp_rw [hu.transfer l h hq]
    exact (cross_test _ _ (tensor_probe (test_jet h l.val) hq)).2.1
  simp_rw [he]
  rw [← integral_finsetSum _ hj]
  simp only [J,← Finset.mul_sum,translated_pairing hv h hq,mul_zero,integral_zero]

/-- For a weak derivative graph, the Hilbert pairing with any annihilator of
the core vanishes. -/
theorem WeakData.orthogonal (hu : WeakData U) (hv : V ∈ graphRangeᗮ) : ⟪U,V⟫ = 0 := by
  let K : Phase → ℝ := fun y => ∑ l : Index, cross (U l) (V l) y
  have hc : Continuous K := continuous_finsetSum _ fun l _ => cross_continuous _ _
  have hb (y : Phase) : ‖K y‖ ≤ ∑ l : Index, (‖U l‖^2 + ‖V l‖^2) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => cross_bound _ _ y)
  have hz := congrFun (tensor_ext hc hb fun _ _ => paired hu hv) 0
  simpa only [K,Pi.zero_apply,cross,add_zero,PiLp.inner_apply,L2.inner_def,
    Real.inner_apply] using hz

/-- Equivalence of the completed classical graph and the weak derivative
definition with an actual phase-space representative. -/
theorem represents_iff : Represents f U ↔
    Measurable f ∧ U base =ᵐ[phaseVolume] f ∧ WeakData U :=
  ⟨fun h => ⟨h.measurable,h.base_eq,h.weakData⟩,fun ⟨hm,he,hu⟩ =>
    range_criterion hm he (fun _ hv => hu.orthogonal hv)⟩

/-- The H²_x(L²_v) collision estimate for arbitrary weak Sobolev
representatives, without a core-density assumption. -/
theorem weak_collision_bound : ∃ C > (0:ℝ), ∀ {f g : Phase → ℝ} {U V : Data},
    Measurable f → U base =ᵐ[phaseVolume] f → WeakData U →
    Measurable g → V base =ᵐ[phaseVolume] g → WeakData V →
    ∃ W : Data, Measurable (collision f g) ∧ W base =ᵐ[phaseVolume] collision f g ∧
      WeakData W ∧ ‖W‖ ≤ C * ‖U‖ * ‖V‖ := by
  obtain ⟨C,hC,h⟩ := collision_bound
  refine ⟨C,hC,?_⟩
  intro f g U V hf he hu hg hd hv
  obtain ⟨W,hw,hb⟩ := h (represents_iff.mpr ⟨hf,he,hu⟩) (represents_iff.mpr ⟨hg,hd,hv⟩)
  exact ⟨W,hw.measurable,hw.base_eq,hw.weakData,hb⟩

end BoltzmannBlowup.Fluid.H2
