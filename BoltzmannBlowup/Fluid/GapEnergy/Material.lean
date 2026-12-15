module

public import BoltzmannBlowup.Fluid.GapEnergy.Trajectory

/-!
# Material primitives in the H² graph

For `sec:regular`, a scalar integral identity along almost all free
trajectories gives the H²-valued integral identity. The zeroth slot
determines all weak derivatives. Testing that slot against arbitrary
phase L² functions and applying Fubini identifies the Bochner integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

/-- Extraction of the zeroth derivative as a continuous map into phase L². -/
def value : H2.X →L[ℝ] Lp ℝ 2 phaseVolume :=
  (PiLp.proj 2 (fun _ : H2.Index => Lp ℝ 2 phaseVolume) H2.base).comp
    H2.graphRange.topologicalClosure.subtypeL

/-- No higher derivative freedom is lost when extracting the zeroth slot. -/
theorem value_injective : Function.Injective value := by
  intro u v h
  refine H2.X.ext ?_
  change (value u : Phase → ℝ) =ᵐ[phaseVolume] value v
  rw [h]

variable {ε S t : ℝ} {v u : ℝ → H2.X} {q : Series}

private theorem time_phase (hq : Strip S q) (hv : ContinuousOn v (Icc 0 S))
    (hb : ∀ t ∈ Icc 0 S, value (v t) =ᵐ[phaseVolume] q t) :
    MemLp (Function.uncurry q) 2 ((volume.restrict (Icc 0 S)).prod phaseVolume) := by
  have hm : AEStronglyMeasurable (Function.uncurry q)
      ((volume.restrict (Icc 0 S)).prod phaseVolume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hq.cont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (value.continuous.comp_continuousOn hv)
  refine (memLp_two_iff_integrable_sq hm).mpr
    (integrable_time_phase (f := fun t z => q t z ^ 2) (C := K^2)
      (hq.cont.pow 2) ?_)
  intro s hs
  have h := (Lp.memLp _).ae_eq (hb s hs)
  refine ⟨h.integrable_sq,?_⟩
  simp only [Real.norm_eq_abs,abs_sq]
  have he : h.toLp _ = value (v s) := Lp.ext (h.coeFn_toLp.trans (hb s hs).symm)
  rw [← LerayEntropy.norm_square h,he]
  exact pow_le_pow_left₀ (norm_nonneg _) (hK s hs) 2

private theorem inner_value {x : H2.X} {f : Phase → ℝ}
    (hx : value x =ᵐ[phaseVolume] f) (w : Lp ℝ 2 phaseVolume) :
    ⟪w,value x⟫ = ∫ z, f z * w z ∂phaseVolume := by
  rw [L2.inner_def]
  exact integral_congr_ae (hx.mono fun z hz => by simp [hz])

/-- Convert a phasewise primitive into the full H² primitive. -/
theorem integral_eq (hq : Strip S q) (hv : ContinuousOn v (Icc 0 S))
    (hb : ∀ t ∈ Icc 0 S, value (v t) =ᵐ[phaseVolume] q t)
    (ht : t ∈ Icc 0 S) {y : H2.X}
    (hy : value y =ᵐ[phaseVolume] (fun z => ∫ s in Icc 0 t, q s z)) :
    y = ∫ s in 0..t, v s := by
  have hi : IntegrableOn v (Icc 0 t) :=
    (hv.mono (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc
  have hw : MemLp (Function.uncurry q) 2 ((volume.restrict (Icc 0 t)).prod phaseVolume) :=
    (time_phase hq hv hb).mono_measure (Measure.prod_mono (Measure.restrict_mono
      (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl)
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  apply value_injective
  refine ext_inner_left ℝ fun w => ?_
  rw [inner_value hy,← value.integral_comp_comm hi,← integral_inner (value.integrable_comp hi)]
  have hip : Integrable (Function.uncurry (fun s z => q s z * w z))
      ((volume.restrict (Icc 0 t)).prod phaseVolume) :=
    hw.integrable_mul ((Lp.memLp w).comp_snd _)
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hip]
  exact setIntegral_congr_fun measurableSet_Icc fun s hs =>
    (inner_value (hb s (Icc_subset_Icc le_rfl ht.2 hs)) w).symm

/-- The H² primitive in free transport coordinates gives Duhamel's formula
on every closed subinterval. -/
theorem mild_of_primitive (hu : ContinuousOn u (Icc 0 S))
    (h : ∀ t ∈ Icc 0 S,
      H2.equation.material ε u t - H2.equation.material ε u 0 =
        ∫ s in 0..t, H2.equation.shift (s / ε) (H2.equation.source ε (u s))) :
    H2.equation.Mild ε u (Icc 0 S) := by
  let D := H2.equation
  let V := fun s => D.shift (s / ε) (D.source ε (u s))
  have hc : ContinuousOn V (Icc 0 S) := D.free_source_continuous ε hu
  refine ⟨hu,fun a b hab hs => ?_⟩
  have ha := hs (left_mem_Icc.mpr hab)
  have hb := hs (right_mem_Icc.mpr hab)
  have he : (∫ s in a..b, V s) = D.material ε u b - D.material ε u a := by
    have hi : IntervalIntegrable V volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
        ((hc.mono (Icc_subset_Icc le_rfl ha.2)).integrableOn_Icc)
    have hj : IntervalIntegrable V volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hc.mono hs).integrableOn_Icc
    rw [← sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hi hj).symm]
    unfold V D
    rw [← h b hb,← h a ha]
    abel
  unfold V at he
  have hh := congrArg (D.shift (-(b/ε))) he
  rw [map_sub,D.undo,H2.Dynamics.material,D.shift_add,
    ← LinearIsometry.intervalIntegral_comp_comm] at hh
  have htime (t : ℝ) : -(b/ε) + t/ε = (t-b)/ε := by rw [sub_div]; abel
  simp_rw [D.shift_add,htime] at hh
  exact sub_eq_iff_eq_add'.mp hh.symm

end BoltzmannBlowup.Fluid.GapEnergy
