module

public import BoltzmannBlowup.Fluid.Global.Log
public import BoltzmannBlowup.Fluid.Global.Approximation

/-!
# Velocity slices of the approximate evolutions

Remark 4 (`sec:conclude`). The pointwise comparison bound is available on
every nonnegative slice. Its integral in space is bounded by total
relative entropy plus the dissipation on that slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

open Averaging

variable {ε t U R : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas}

namespace Approximation

/-- All capped approximations satisfy the local velocity conditions. -/
theorem velocity (h : Approximation ε f a F) (i : ℕ) (ht : 0 ≤ t) (x : Vel) :
    Slice (F i t x) := by
  have hs := h.solution i
  obtain ⟨B,hb⟩ := hs.slab ht
  obtain ⟨K,hK,hk⟩ := hs.log_bound ht
  have hv := hb.slice t ⟨ht,le_rfl⟩ x
  have hp := hs.positive t ht x
  have hl := hk t ⟨ht,le_rfl⟩ x
  refine ⟨⟨B,hv⟩,hp,?_,(Moments.local_identity hv.second_moment hp hK hl).1⟩
  have hq : Integrable (fun v => F i t x v * Moments.logRatio v (F i t x v)) := by
    refine (hv.second_moment.integrable.const_mul K).mono' ?_ (.of_forall fun v => ?_)
    · have hm := continuous_M.measurable
      have hf := hv.meas
      unfold Moments.logRatio
      exact (hf.mul (hf.div hm).log).aestronglyMeasurable
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hl v) (abs_nonneg _)).trans_eq (by
      unfold Moments.vWeight
      ring)
  exact (hq.sub hv.integrable).add integrable_M

/-- The spatial integral of the budget on any ball is controlled by
the initial entropy and the instantaneous dissipation. -/
theorem spatial_budget (h : Approximation ε f a F) (i : ℕ) (ht : 0 ≤ t) (R : ℝ) :
    Integrable (fun x => budget (a i) (F i t x)) (BV R) ∧
    (∫ x, budget (a i) (F i t x) ∂BV R) ≤ entropy f + Capped.dissipation (a i) (F i) t := by
  have he := (h.slice i ht).integrable
  have hd := (h.solution i).production_integrable (h.spatial i) ht
  have hi : Integrable (fun x => budget (a i) (F i t x)) :=
    he.integral_prod_left.add hd.integral_prod_left
  refine ⟨hi.integrableOn,(setIntegral_le_integral hi (.of_forall fun x =>
    (h.velocity i ht x).budget_nonneg (h.solution i).cap)).trans ?_⟩
  refine le_trans ?_ (add_le_add (h.slice i ht).le le_rfl)
  unfold entropy Capped.dissipation
  rw [integral_prod _ he,integral_prod _ hd,← integral_add he.integral_prod_left hd.integral_prod_left]
  exact le_rfl


/-- Clamp times before invoking Fubini, so continuity is needed only
on the actual slab, even for everywhere-defined representatives. -/
def clamped (U t : ℝ) := min U (max 0 t)

/-- Times clamped to a nonempty slab lie in it. -/
theorem clamped_mem (hU : 0 ≤ U) (t : ℝ) : clamped U t ∈ Icc 0 U :=
  ⟨le_min hU (le_max_left _ _),min_le_left _ _⟩

/-- The clamp has no effect in the time interval of integration. -/
theorem clamped_eq (ht : t ∈ Icc 0 U) : clamped U t = t :=
  (congrArg (min U) (max_eq_right ht.1)).trans (min_eq_right ht.2)

/-- Measurability of the time-dependent budget. -/
theorem budget_meas (h : Approximation ε f a F) (i : ℕ) (hU : 0 ≤ U) :
    StronglyMeasurable (fun z : ST => budget (a i) (F i (clamped U z.1) z.2)) := by
  have hs := h.solution i
  have hc : Continuous (clamped U) := by unfold clamped; fun_prop
  have hp : Continuous (fun z : ST × (Vel × CollisionSpace) =>
      Capped.production (a i) (F i) (clamped U z.1.1) (z.1.2,z.2)) :=
    (hs.production_continuous U).comp_continuous
      (f := fun z : ST × (Vel × CollisionSpace) => (clamped U z.1.1, z.1.2, z.2)) (by fun_prop)
      (fun _ => ⟨clamped_mem hU _,trivial⟩)
  have hg : Continuous (fun z : ST × Vel => F i (clamped U z.1.1) z.1.2 z.2) :=
    hs.joint.comp_continuous (f := fun z : ST × Vel => (clamped U z.1.1,z.1.2,z.2))
      (by fun_prop) (fun _ => ⟨(clamped_mem hU _).1,trivial⟩)
  have hm := continuous_M.comp (continuous_snd (X := ST))
  have he : Continuous (fun z : ST × Vel =>
      entropyTerm z.2 (F i (clamped U z.1.1) z.1.2 z.2)) :=
    (hg.mul ((hg.div hm fun _ => (M_pos _).ne').log fun z =>
      (div_pos (hs.positive _ (clamped_mem hU _).1 _ _) (M_pos _)).ne') |>.sub hg).add hm
  exact (he.stronglyMeasurable.integral_prod_right' (ν := volume)).add
    (hp.stronglyMeasurable.integral_prod_right' (ν := volume.prod collisionMeasure))

end Approximation

end Global

end BoltzmannBlowup.Fluid
