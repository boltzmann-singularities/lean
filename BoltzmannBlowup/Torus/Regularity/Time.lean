module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Time integrals and linear frames of phase-regular families (§3.1)

A family `G s` of functions on a finite-dimensional space, `s ∈ [0,1)`, is
*phase regular of order `N`* if each `G s` is `C^N` and its Fréchet
derivatives of order `≤ N` are jointly continuous on `[0,1) × E`. In the
moving frame the signed iteration (`eq:signed`) is a time integral at a fixed
phase point, so phase regularity passes from the collision term to the
next iterate. This file proves the two abstract steps:

* `integral_family_regular`: `w ↦ ∫_{[0,t]} G s w ds` is phase regular,
  and its derivatives are the integrals of the derivatives;
* `frame_family_regular`: composition with a continuous family of linear
  maps preserves phase regularity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of functions on `E`, indexed by time, is phase regular of
order `N` on `[0,1)`. -/
def FamilyRegular (N : ℕ) (G : ℝ → E → ℝ) : Prop :=
  (∀ s ∈ Ico (0 : ℝ) 1, ContDiff ℝ N (G s)) ∧
    ∀ j ≤ N, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j (G p.1) p.2) (Ico 0 1 ×ˢ univ)

omit [NormedSpace ℝ E] in
/-- Freezing the time variable of a map continuous on `[0,1) × E` at the
end points of `[0,S]`. -/
private theorem clamp_continuous {F : Type*} [TopologicalSpace F] {φ : ℝ × E → F}
    (hφ : ContinuousOn φ (Ico 0 1 ×ˢ univ)) {S : ℝ} (hS0 : 0 ≤ S) (hS : S < 1) :
    Continuous (fun p : E × ℝ => φ ((projIcc 0 S hS0 p.2 : ℝ), p.1)) := by
  refine hφ.comp_continuous (f := fun p : E × ℝ => ((projIcc 0 S hS0 p.2 : ℝ), p.1))
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
      continuous_fst) fun p => ⟨⟨(projIcc 0 S hS0 p.2).2.1,
        lt_of_le_of_lt (projIcc 0 S hS0 p.2).2.2 hS⟩, mem_univ _⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem clamp_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ × E → F) {S t : ℝ} (hS0 : 0 ≤ S) (ht : t ∈ Icc 0 S) (w : E) :
    ∫ s in Icc 0 t, φ (s, w) = ∫ s in (0 : ℝ)..t, φ ((projIcc 0 S hS0 s : ℝ), w) := by
  rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  rw [projIcc_of_mem hS0 ⟨hs.1, hs.2.trans ht.2⟩]

/-- The time integral of a phase-regular family is phase regular, with the
integrated derivatives as derivatives. -/
theorem integral_family_regular [ProperSpace E] {N : ℕ} {G : ℝ → E → ℝ} (hG : FamilyRegular N G) :
    FamilyRegular N (fun t w => ∫ s in Icc 0 t, G s w) ∧
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ j ≤ N, ∀ w,
      iteratedFDeriv ℝ j (fun w => ∫ s in Icc 0 t, G s w) w =
        ∫ s in Icc 0 t, iteratedFDeriv ℝ j (G s) w := by
  -- continuity in time of the derivatives at a fixed point
  have hsc (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (j : ℕ) (hj : j ≤ N) (w : E) :
      ContinuousOn (fun s => iteratedFDeriv ℝ j (G s) w) (Icc 0 t) :=
    (hG.2 j hj).comp (f := fun s : ℝ => (s, w)) (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩, mem_univ _⟩
  -- the slice statement
  have hslice (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasFTaylorSeriesUpTo (N : ℕ∞) (fun w => ∫ s in Icc 0 t, G s w)
        (fun w m => ∫ s in Icc 0 t, iteratedFDeriv ℝ m (G s) w) := by
    refine ⟨fun w => ?_, fun m hm w₀ => ?_, fun m hm => ?_⟩
    · have he : ∀ s, iteratedFDeriv ℝ 0 (G s) w =
          (continuousMultilinearCurryFin0 ℝ E ℝ).symm (G s w) := by
        intro s; rw [iteratedFDeriv_zero_eq_comp]; rfl
      simp_rw [he]
      have hc := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
        (μ := volume.restrict (Icc 0 t))
        (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv (fun s => G s w)
      simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hc
      rw [hc]
      simp
    · have hm' : m < N := by exact_mod_cast hm
      obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_closedBall w₀ 1)).exists_bound_of_continuousOn
        ((hG.2 (m + 1) hm').mono (prod_mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
          (subset_univ _)))
      have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Icc 0 t))
        (F := fun w s => iteratedFDeriv ℝ m (G s) w)
        (F' := fun w s => (iteratedFDeriv ℝ (m + 1) (G s) w).curryLeft)
        (bound := fun _ => K) (Metric.ball_mem_nhds w₀ one_pos)
        (Eventually.of_forall fun w => (hsc t ht m hm'.le w).aestronglyMeasurable measurableSet_Icc)
        ((hsc t ht m hm'.le w₀).integrableOn_compact isCompact_Icc)
        (by
          have hc := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ).continuous
          exact (hc.comp_continuousOn (hsc t ht (m + 1) hm' w₀)).aestronglyMeasurable
            measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs w hw => by
          rw [ContinuousMultilinearMap.curryLeft_norm]
          exact hK (s, w) ⟨hs, Metric.ball_subset_closedBall hw⟩)
        (integrableOn_const (by simp))
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs w _ =>
          (contDiff_iff_ftaylorSeries.mp (hG.1 s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)).fderiv m
            (by exact_mod_cast hm') w)
      convert hd using 1
      have := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := volume.restrict (Icc 0 t))
        (E := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) ℝ)
        (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ).toContinuousLinearEquiv
        (fun s => iteratedFDeriv ℝ (m + 1) (G s) w₀)
      exact this.symm
    · have hm' : m ≤ N := by exact_mod_cast hm
      have hc := clamp_continuous (hG.2 m hm') ht.1 ht.2
      have he : (fun w => ∫ s in Icc 0 t, iteratedFDeriv ℝ m (G s) w) =
          fun w => ∫ s in (0 : ℝ)..t, iteratedFDeriv ℝ m (G (projIcc 0 t ht.1 s : ℝ)) w := by
        funext w
        exact clamp_integral (fun p : ℝ × E => iteratedFDeriv ℝ m (G p.1) p.2) ht.1
          ⟨ht.1, le_rfl⟩ w
      rw [he]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun w s => iteratedFDeriv ℝ m (G (projIcc 0 t ht.1 s : ℝ)) w) hc continuous_const
  have hid (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (j : ℕ) (hj : j ≤ N) (w : E) :
      iteratedFDeriv ℝ j (fun w => ∫ s in Icc 0 t, G s w) w =
        ∫ s in Icc 0 t, iteratedFDeriv ℝ j (G s) w :=
    ((hslice t ht).eq_iteratedFDeriv (by exact_mod_cast hj) w).symm
  refine ⟨⟨fun t ht => (hslice t ht).contDiff, fun j hj => ?_⟩, hid⟩
  intro p hp
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = (1 + p.1) / 2 := ⟨_, rfl⟩
  have hp1 := hp.1.2
  have hS0 : 0 ≤ S := by have := hp.1.1; rw [hSdef]; positivity
  have hS1 : S < 1 := by linarith
  have hΨ := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀ := 0) (μ := volume) (f := fun w s => iteratedFDeriv ℝ j (G (projIcc 0 S hS0 s : ℝ)) w)
    (clamp_continuous (hG.2 j hj) hS0 hS1)
  have hΨ' : Continuous (fun q : ℝ × E =>
      ∫ s in (0 : ℝ)..q.1, iteratedFDeriv ℝ j (G (projIcc 0 S hS0 s : ℝ)) q.2) :=
    hΨ.comp continuous_swap
  have heq : ∀ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set E), q.1 ≤ S →
      iteratedFDeriv ℝ j (fun w => ∫ s in Icc 0 q.1, G s w) q.2 =
        ∫ s in (0 : ℝ)..q.1, iteratedFDeriv ℝ j (G (projIcc 0 S hS0 s : ℝ)) q.2 := by
    intro q hq hqS
    rw [hid q.1 hq.1 j hj q.2]
    exact clamp_integral (fun p : ℝ × E => iteratedFDeriv ℝ j (G p.1) p.2) hS0 ⟨hq.1.1, hqS⟩ q.2
  refine hΨ'.continuousWithinAt.congr_of_eventuallyEq ?_ (heq p hp (by linarith))
  have hnhds : {q : ℝ × E | q.1 < S} ∈ 𝓝 p :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds (by show p.1 < S; linarith)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with q hq hqS
  exact heq q hq (le_of_lt hqS)

/-- Composition with a continuous family of linear maps preserves phase
regularity. -/
theorem frame_family_regular {N : ℕ} {G : ℝ → E → ℝ} (hG : FamilyRegular N G)
    (L : ℝ → E →L[ℝ] E) (hL : Continuous L) :
    FamilyRegular N (fun t w => G t (L t w)) := by
  refine ⟨fun t ht => (hG.1 t ht).comp (L t).contDiff, fun j hj => ?_⟩
  have hrep : ∀ p : ℝ × E, p ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set E) →
      iteratedFDeriv ℝ j (fun w => G p.1 (L p.1 w)) p.2 =
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin j => E) (fun _ : Fin j => E) ℝ (fun _ => L p.1)
          (iteratedFDeriv ℝ j (G p.1) (L p.1 p.2)) := by
    intro p hp
    exact (L p.1).iteratedFDeriv_comp_right (hG.1 p.1 hp.1) p.2 (by exact_mod_cast hj)
  refine ContinuousOn.congr ?_ hrep
  have h1 : ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j (G p.1) (L p.1 p.2))
      (Ico 0 1 ×ˢ univ) :=
    (hG.2 j hj).comp (continuous_fst.prodMk ((hL.comp continuous_fst).clm_apply
      continuous_snd)).continuousOn fun p hp => ⟨hp.1, mem_univ _⟩
  have h2 : Continuous (fun p : ℝ × E =>
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin j => E) (fun _ : Fin j => E) ℝ (fun _ => L p.1)) :=
    (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin j => E) (fun _ : Fin j => E) ℝ).cont.comp
      (continuous_pi fun _ => hL.comp continuous_fst)
  exact h2.continuousOn.clm_apply h1

/-- The sum of two phase-regular families is phase regular. -/
theorem FamilyRegular.add {N : ℕ} {G G' : ℝ → E → ℝ} (hG : FamilyRegular N G)
    (hG' : FamilyRegular N G') : FamilyRegular N (fun t w => G t w + G' t w) := by
  refine ⟨fun t ht => (hG.1 t ht).add (hG'.1 t ht), fun j hj => ?_⟩
  refine ((hG.2 j hj).add (hG'.2 j hj)).congr fun p hp => ?_
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ N := by exact_mod_cast hj
  exact iteratedFDeriv_add_apply ((hG.1 p.1 hp.1).contDiffAt.of_le hj')
    ((hG'.1 p.1 hp.1).contDiffAt.of_le hj')

/-- A time-independent `C^N` function is a phase-regular family. -/
theorem FamilyRegular.const {N : ℕ} {f : E → ℝ} (hf : ContDiff ℝ N f) :
    FamilyRegular N (fun _ => f) :=
  ⟨fun _ _ => hf, fun j hj => ((hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp
    continuous_snd).continuousOn⟩

/-- Phase regularity only depends on the family on `[0,1)`. -/
theorem FamilyRegular.congr {N : ℕ} {G G' : ℝ → E → ℝ} (hG : FamilyRegular N G)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, G t = G' t) : FamilyRegular N G' := by
  refine ⟨fun t ht => h t ht ▸ hG.1 t ht, fun j hj => (hG.2 j hj).congr fun p hp => ?_⟩
  simp only [h p.1 hp.1]

end BoltzmannBlowup.Torus
