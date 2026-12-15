module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Range

/-!
# Translated and reflected tensor tests

The density argument for §2 (`sec:regular`, `eq:approx`) moves every weak
spatial derivative onto a reflected tensor test. `WeakData.transfer` and
`translated_pairing` implement this operation and its orthogonality identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

variable {u q : Vel → ℝ} {U V : Data}

/-- A rank-one test on phase space. -/
def tensor (u q : Vel → ℝ) (z : Phase) : ℝ := u z.1 * q z.2

/-- Smooth compact factors produce a smooth compact test. -/
theorem tensor_probe (hu : Test u) (hq : Test q) : Probe (tensor u q) := by
  refine ⟨(hu.smooth.comp contDiff_fst).mul (hq.smooth.comp contDiff_snd),?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (hu.compact.isCompact.prod hq.compact.isCompact) (fun z hz => ?_)
  change u z.1 * q z.2 ≠ 0 at hz
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
  exact ⟨subset_closure (show z.1 ∈ Function.support u from h₁),
    subset_closure (show z.2 ∈ Function.support q from h₂)⟩

/-- A smooth compact velocity test belongs to the admissible velocity class. -/
theorem test_mode (hq : Test q) : Mode q :=
  ⟨hq.smooth.continuous,test_mem hq,
    hq.compact.exists_bound_of_continuous hq.smooth.continuous⟩

/-- Test functions are stable under translations. -/
theorem translated_test (hu : Test u) (y : Vel) : Test (fun x => u (x-y)) :=
  ⟨hu.smooth.comp (contDiff_id.sub contDiff_const),hu.compact.comp_homeomorph
    (Homeomorph.subRight y)⟩

/-- Translation commutes with spatial differentiation. -/
theorem translated_derivative (hu : Test u) (y : Vel) (l : List Idx) :
    xDeriv l (fun x => u (x-y)) = fun x => xDeriv l u (x-y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    have hm := ((test_jet hu l).smooth.differentiable (by simp) (x-y)).hasFDerivAt
    have hc := hm.comp (f := fun t => t-y) x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
    change fderiv ℝ (xDeriv l (fun t => u (t-y))) x (axis i) = _
    rw [ih]
    change fderiv ℝ ((xDeriv l u) ∘ (fun t => t-y)) x (axis i) = _
    rw [hc.fderiv]
    rfl

/-- Orthogonality applies to every translated tensor graph. -/
theorem translated_pairing (hv : V ∈ graphRangeᗮ) (hu : Test u) (hq : Test q) (y : Phase) :
    (∑ l : Index, ∫ z, tensor (xDeriv l.val u) q (z-y) * V l z ∂phaseVolume) = 0 := by
  have hc := Core.tensor (translated_test hu y.1) (test_mode (translated_test hq y.2))
  have hh := (Submodule.mem_orthogonal _ _).mp hv _ ⟨_,hc,rfl⟩
  rw [graph_pairing] at hh
  refine Eq.trans (Finset.sum_congr rfl (fun l _ => ?_)) hh
  rw [Core.slot_tensor (translated_test hu y.1) (fun v => q (v-y.2)),translated_derivative hu]
  rfl

private theorem reflected (hu : Test u) (y : Vel) : Test (fun x => u (y-x)) :=
  ⟨hu.smooth.comp (contDiff_const.sub contDiff_id),hu.compact.comp_homeomorph
    (Homeomorph.subLeft y)⟩

private theorem reflected_D (hu : Test u) (y : Vel) (i : Idx) :
    D i (fun x => u (y-x)) = fun x => -D i u (y-x) := by
  funext x
  have hm := (hu.smooth.differentiable (by simp) (y-x)).hasFDerivAt
  have hc := hm.comp (f := fun t => y-t) x ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y)
  change fderiv ℝ (u ∘ (fun t => y-t)) x (axis i) = -(fderiv ℝ u (y-x) (axis i))
  rw [hc.fderiv]
  simp

private theorem shift (h : WeakData U) {i : Idx} {l : List Idx}
    (hl : l ∈ words 2) (hi : i :: l ∈ words 2)
    (hu : Test u) (hq : Test q) (y : Phase) :
    (∫ z, U ⟨i :: l,hi⟩ z * tensor u q (y-z) ∂phaseVolume) =
      ∫ z, U ⟨l,hl⟩ z * tensor (D i u) q (y-z) ∂phaseVolume := by
  have ht := h hl hi (tensor_probe (reflected hu y.1) (reflected hq y.2))
  unfold tensor at *
  rw [Core.slot_tensor (reflected hu y.1) (fun v => q (y.2-v))] at ht
  have he : xDeriv [i] (fun x => u (y.1-x)) = fun x => -D i u (y.1-x) := reflected_D hu y.1 i
  simp_rw [he,neg_mul,mul_neg,integral_neg] at ht
  exact neg_injective ht.symm

/-- Move both weak derivatives onto a reflected tensor. The two minus signs
from reflection and from integration by parts cancel at each step. -/
theorem WeakData.transfer (h : WeakData U) (l : Index)
    (hu : Test u) (hq : Test q) (y : Phase) :
    (∫ z, U l z * tensor u q (y-z) ∂phaseVolume) =
      ∫ z, U base z * tensor (xDeriv l.val u) q (y-z) ∂phaseVolume := by
  rcases l with ⟨_ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩,hl⟩
  · rfl
  · exact shift h base.property hl hu hq y
  · have hj : [j] ∈ words 2 := mem_words.mpr (by simp)
    rw [shift h hj hl hu hq y,shift h (l := []) base.property hj (hu.coord i) hq y,
      D_comm hu.smooth j i]
    rfl
  · simp [mem_words] at hl

end BoltzmannBlowup.Fluid.H2
