module

public import BoltzmannBlowup.Fluid.LerayAveraging.TimeTriangle

/-!
# The Leray equation against general space-time tests

In Remark 4 of `sec:conclude`, the static momentum law implies the
full identity for smooth compactly supported solenoidal probes. Both
endpoint terms are retained, so tests need not vanish at either end
of the time interval. The viscous stress carries the viscosity two
of `eq:NS`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging
open Pressure (D)

variable {u w f : Field} {G : MatrixField} {T U : ℝ} {W : Fin 3 → ST → ℝ}

/-- Distributional incompressibility against any smooth compact space-time test. -/
theorem LerayRepresentative.spacetime_incompressible (h : LerayRepresentative u w G f T)
    (hU : 0 ≤ U) {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∑ i, ∫ z, fieldComponent w i z * testD i φ z ∂slab U) = 0 := by
  have hi (i : Fin 3) : Integrable
      (fun z => fieldComponent w i z * testD i φ z) (slab U) := by
    have ht : MemLp (testD i φ) 2 (slab U) :=
      (Korn.testD_continuous hφ i).memLp_of_hasCompactSupport (Korn.testD_compact hφ hs i)
    exact (memLp_piLp_iff.mp (h.flow.mem U hU) i).integrable_mul ht
  simp_rw [fun i => integral_prod _ (hi i)]
  rw [← integral_finsetSum _ (fun i _ => (hi i).integral_prod_left)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact h.incompressible _ (Korn.slice_kernel hφ hs t) t ht.1

private theorem initial_temporal {g : Vel → ℝ} {φ : ST → ℝ}
    (hg : MemLp g 2 volume) (hU : 0 ≤ U) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Integrable (fun t => ∫ x, g x * testT φ (t,x)) (Averaging.times U) ∧
    (∫ t, (∫ x, g x * testT φ (t,x)) ∂Averaging.times U) =
      (∫ x, g x * φ (U,x)) - ∫ x, g x * φ (0,x) := by
  have hd : MemLp (testT φ) 2 (slab U) :=
    (Korn.testT_smooth hφ).continuous.memLp_of_hasCompactSupport (Korn.testT_compact hs)
  have hi : Integrable (fun z => g z.2 * testT φ z) (slab U) :=
    (hg.comp_snd _).integrable_mul hd
  have hb (t : ℝ) : Integrable (fun x => g x * φ (t,x)) := by
    have hv := Korn.slice_kernel hφ hs t
    have hm : MemLp (fun x => φ (t,x)) 2 volume :=
      hv.smooth.continuous.memLp_of_hasCompactSupport hv.compact
    exact hg.integrable_mul hm
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi, integral_prod_symm _ hi, ← integral_sub (hb U) (hb 0)]
  exact integral_congr_ae (.of_forall fun x => by
    dsimp only
    rw [integral_const_mul, Korn.integral_testT hφ _ hU,mul_sub])

/-- The convective and viscous terms are integrable together on each bounded box. -/
theorem WeakFlow.flux_box {g : Vel → Vel} (h : WeakFlow w G g)
    (hU : 0 ≤ U) (i j : Fin 3) (R : ℝ) :
    Integrable (fun z => w z.1 z.2 j * w z.1 z.2 i - 2 * G i j z) (box U R) := by
  have hm : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hw (k : Fin 3) : MemLp (fieldComponent w k) 2 (box U R) :=
    (memLp_piLp_iff.mp (h.mem U hU) k).mono_measure hm
  have hg : MemLp (G i j) 2 (slab U) := by
    rw [slab_eq_future]
    exact (h.gradient.mem i j).restrict _
  exact ((hw j).integrable_mul (hw i)).sub
    (((hg.mono_measure hm).integrable (by norm_num)).const_mul 2)

/-- General time-dependent weak momentum law, including the initial velocity
and the weakly continuous terminal value. -/
theorem LerayRepresentative.spacetime (h : LerayRepresentative u w G f T) (hU : 0 ≤ U)
    (hw : ∀ j, ContDiff ℝ ∞ (W j)) (hs : ∀ j, HasCompactSupport (W j))
    (hd : ∀ z, (∑ i, testD i (W i) z) = 0) :
    (∑ j, ∫ x, w U x j * W j (U,x)) - (∑ j, ∫ x, f 0 x j * W j (0,x)) =
      (∑ j, ∫ z, fieldComponent w j z * testT (W j) z ∂slab U) +
        ∑ j, ∑ i, ∫ z, (w z.1 z.2 j * w z.1 z.2 i - 2 * G i j z) *
          testD i (W j) z ∂slab U := by
  let P (j : Fin 3) (t : ℝ) := ∫ x, w t x j * testT (W j) (t,x)
  let B (j : Fin 3) (t : ℝ) := ∫ x, f 0 x j * testT (W j) (t,x)
  let A (j i : Fin 3) (z : ST) := w z.1 z.2 j * w z.1 z.2 i - 2 * G i j z
  let L (j i : Fin 3) (t : ℝ) := ∫ z, A j i z * testT (testD i (W j)) (t,z.2) ∂slab t
  have h₁ (j) : Integrable (fun z => fieldComponent w j z * testT (W j) z) (slab U) :=
    (memLp_piLp_iff.mp (h.flow.mem _ hU) j).integrable_mul
      (show MemLp (testT (W j)) 2 (slab U) from
        (Korn.testT_smooth (hw j)).continuous.memLp_of_hasCompactSupport
          (Korn.testT_compact (hs j)))
  have h₂ (j) := initial_temporal (g := fun x => f 0 x j)
    (memLp_piLp_iff.mp h.flow.initial j) hU (hw j) (hs j)
  have h₃ (j i) := Korn.flux_triangle (A := A j i) (h.flow.flux_box hU i j)
    (Korn.testD_smooth (hw j) i) (Korn.testD_compact (hw j) (hs j) i)
  have hP (j) (_ : j ∈ Finset.univ) : Integrable (P j) (Averaging.times U) :=
    (h₁ j).integral_prod_left
  have hB (j) (_ : j ∈ Finset.univ) : Integrable (B j) (Averaging.times U) := (h₂ j).1
  have hL (j i) (_ : i ∈ Finset.univ) : Integrable (L j i) (Averaging.times U) := (h₃ j i).1
  have hE : (∫ t, (∑ j, P j t) - (∑ j, B j t) ∂Averaging.times U) =
      ∫ t, (∑ j, ∑ i, L j i t) ∂Averaging.times U := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht' := h.momentum (fun j x => testT (W j) (t,x))
      (fun j => Korn.slice_kernel (Korn.testT_smooth (hw j)) (Korn.testT_compact (hs j)) t)
      (fun x => Korn.testT_div hw hd (t,x)) t ht.1
    refine ht'.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
    unfold L
    rw [← Korn.testT_comm (hw j) i]
    rfl
  have hh := h.momentum (fun j x => W j (U,x))
    (fun j => Korn.slice_kernel (hw j) (hs j) U) (fun x => hd (U,x)) U hU
  rw [integral_sub (integrable_finsetSum _ hP) (integrable_finsetSum _ hB),
    integral_finsetSum _ hP,integral_finsetSum _ hB,
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ (hL j))] at hE
  have hp (j) : (∫ t, P j t ∂Averaging.times U) =
      ∫ z, fieldComponent w j z * testT (W j) z ∂slab U :=
    (integral_prod _ (h₁ j)).symm
  simp_rw [hp, fun j => integral_finsetSum _ (hL j), B, L,
    fun j => (h₂ j).2, fun j i => (h₃ j i).2, Finset.sum_sub_distrib] at hE
  unfold A testD at hE
  unfold testD
  linarith only [hh,hE]

end BoltzmannBlowup.Fluid.LerayEntropy
