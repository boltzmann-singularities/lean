module

public import BoltzmannBlowup.Fluid.LerayAveraging.Moments

/-!
# Spatial translations in the phase cylinder

In the proof of the Leray limit for Remark 4 (`sec:conclude`), a
translation of a small projection error is still small after enlarging
the spatial ball. For each individual index, strong continuity of the
L² translation group suffices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy

variable {f : ST × Vel → ℝ} {U R A : ℝ} {y : Vel}

/-- Spatial translation acting on time, position and velocity. -/
def spatialMap (y : Vel) (p : ST × Vel) := ((p.1.1, p.1.2 + y), p.2)

/-- Spatial translation difference of a full phase density. -/
def translate (y : Vel) (f : ST × Vel → ℝ) (p : ST × Vel) : ℝ :=
  f (spatialMap y p) - f p

/-- Translation of space alone preserves Lebesgue measure in all variables. -/
theorem spatialMap_preserving (y : Vel) :
    MeasurePreserving (spatialMap y) volume volume := by
  rw [Measure.volume_eq_prod ST Vel]
  exact (spatial_preserving y).prod (MeasurePreserving.id volume)

/-- The spatial difference of the time-localized representative reproduces
the difference of the original density on each cylinder. -/
theorem translate_eq (U R : ℝ) (G : Gas) (y : Vel) :
    translate y (restrictTime U G) =ᵐ[cylinder U R] shiftV y G := by
  rw [cylinder_eq]
  filter_upwards [ae_restrict_mem ((region_compact U R).measurableSet.prod
    (MeasurableSet.univ (α := Vel)))] with p hp
  have ht := (mem_region.mp hp.1).1
  rw [translate, restrictTime_eq (p := spatialMap y p) G ht, restrictTime_eq G ht]
  rfl

/-- Cylinder restriction is bounded by full volume. -/
theorem cylinder_le (U R : ℝ) : cylinder U R ≤ volume := by
  rw [cylinder_eq]
  exact Measure.restrict_le_self

/-- The translated local L² norm is controlled on the ball with one extra unit of radius. -/
theorem translate_local (hf : SquareBound (cylinder U (R + 1)) f A) (hy : ‖y‖ ≤ 1) :
    SquareBound (cylinder U R) (translate y f) (4 * A) := by
  rw [cylinder_eq] at hf ⊢
  have hp := (spatialMap_preserving y).restrict_preimage
    ((region_compact U (R + 1)).measurableSet.prod (MeasurableSet.univ (α := Vel)))
  have h₁ := reduce (hf.comp hp) (ν := volume.restrict (region U R ×ˢ (univ : Set Vel)))
    (Measure.restrict_mono (by
      intro p h
      obtain ⟨ht, hx⟩ := mem_region.mp h.1
      exact ⟨mem_region.mpr ⟨ht, (norm_add_le _ _).trans (add_le_add hx hy)⟩, trivial⟩) le_rfl)
  have h₂ := reduce hf (ν := volume.restrict (region U R ×ˢ (univ : Set Vel)))
    (Measure.restrict_mono (prod_mono
      (region_mono le_rfl (le_add_of_nonneg_right zero_le_one)) Subset.rfl) le_rfl)
  exact (h₁.sub h₂).widen (by linarith)

/-- The square of the Hilbert norm is the integral of the actual representative squared. -/
theorem square_norm {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Strong continuity for the pullback of a single L² representative under a
continuous family of measure-preserving maps tending to the identity. -/
theorem strong_continuity {X : Type*} [TopologicalSpace X] {o : X}
    (hf : MemLp f 2 volume) (d : X → C(ST × Vel, ST × Vel)) (hd : Continuous d)
    (hp : ∀ x, MeasurePreserving (d x) volume volume) (ho : ∀ z, d o z = z) :
    Tendsto (fun x => ∫ z, (f (d x z) - f z) ^ 2) (𝓝 o) (𝓝 0) := by
  have hc : Continuous (fun x => Lp.compMeasurePreserving (d x) (hp x) (hf.toLp f)) :=
    continuous_const.compMeasurePreservingLp hd hp (by simp)
  have ht := (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto o)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  refine ht.congr fun x => ?_
  rw [dist_eq_norm, Lp.toLp_compMeasurePreserving, Lp.toLp_compMeasurePreserving,
    ← MemLp.toLp_sub, square_norm]
  simp only [Pi.sub_apply, Function.comp_apply, ho]

/-- A single L² density is strongly continuous under spatial translations. -/
theorem translate_continuous (hf : MemLp f 2 volume) :
    Tendsto (fun y : Vel => ∫ p, translate y f p ^ 2) (𝓝 0) (𝓝 0) := by
  let d (y : Vel) : C(ST × Vel, ST × Vel) := ⟨spatialMap y, by unfold spatialMap; fun_prop⟩
  have hd : Continuous d := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Vel × ST × Vel => spatialMap p.1 p.2)
    unfold spatialMap
    fun_prop
  exact strong_continuity hf d hd spatialMap_preserving (fun z => by simp [d, spatialMap])

end BoltzmannBlowup.Fluid.LerayAveraging
