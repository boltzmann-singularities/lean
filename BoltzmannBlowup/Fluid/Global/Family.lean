module

public import BoltzmannBlowup.Fluid.Global.Main
public import BoltzmannBlowup.Fluid.Conclusion.Diagonal
public import BoltzmannBlowup.Fluid.LerayEntropy.Basic

/-!
# Both singular families admit global continuations

Remark 4 (`sec:conclude`). Each continuation agrees pointwise with the
mild solution on a closed interval past the focus. The scaled initial
entropy tends to the initial energy of the same fluid solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Parabolic

variable {ε : ℕ → ℝ} {T : ℝ} {u w : Field} {F G : ℕ → Gas}

/-- The global extension, including its agreement with the original
mild solutions and its entropy-matched preparation. -/
structure GlobalFamily (ε : ℕ → ℝ) (T : ℝ) (u : Field) (F G : ℕ → Gas) : Prop where
  /-- Positive Knudsen numbers. -/
  positive : ∀ n, 0 < ε n
  /-- The incompressible scaling. -/
  small : Tendsto ε atTop (𝓝 0)
  /-- Preparation for the given velocity. -/
  prepared : PreparedFamily ε T u F
  /-- The future renormalised equations at every scale. -/
  global_solution : ∀ n, Renormalized.Global (ε n) 0 (G n)
  /-- Equality including the entire longer mild interval. -/
  agreement : ∀ n, ∀ t ≤ U T n, G n t = F n t

/-- The initial values are unchanged. -/
theorem GlobalFamily.initial (h : GlobalFamily ε T u F G) (hT : 0 < T) (n : ℕ) :
    G n 0 = F n 0 := h.agreement n _ (hT.trans (U_gt hT n)).le

/-- Energy matching at time zero. -/
theorem GlobalFamily.entropy (h : GlobalFamily ε T u F G) (hT : 0 < T) :
    Tendsto (fun n => ((ε n)^2)⁻¹ * Fluid.entropy (G n 0))
      atTop (𝓝 ((∫ x, ‖u 0 x‖^2) / 2)) := by
  simpa only [h.initial hT] using (show Tendsto
    (fun n => ((ε n)^2)⁻¹ * Fluid.entropy (F n 0)) atTop
    (𝓝 ((∫ x, ‖u 0 x‖^2) / 2)) from h.prepared.entropy_limit)

/-- The global family satisfies the uniform scaled entropy bound. -/
theorem GlobalFamily.family (h : GlobalFamily ε T u F G) (hT : 0 < T) :
    ∃ C > (0:ℝ), LerayEntropy.Family ε G C := by
  obtain ⟨C,hC⟩ := (h.entropy hT).bddAbove_range
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    h.global_solution,h.small,fun n => ?_⟩
  rw [mul_comm,← inv_mul_le_iff₀ (pow_pos (h.positive n) 2)]
  exact (hC (mem_range_self n)).trans (le_max_right _ _)


/-- Each of the singular solutions extends globally without changing
the classical or mild evolution on the initial slab. -/
theorem Focused.global {e W S d : ℝ} {H : Gas} {b : Bool}
    (h : Focused e T W S d u w b H) (he : 0 < e) (hT : 0 < T) (hW : T < W) :
    ∃ K : Gas, Renormalized.Global e 0 K ∧ ∀ t ≤ W, K t = H t := by
  obtain ⟨ht,_,_,_,hc,hF,hl⟩ := h.extended
  exact Global.continuation he hT.le (hT.trans hW).le hF ht hc hl

/-- The same diagonal carries both global extensions. Neither the spatial
singularity nor the alternative at vanishing density scale is changed. -/
theorem Diagonal.global (h : Diagonal ε T u w) (hT : 0 < T) (hu : NS T u) (b : Bool) :
    ∃ F G, GlobalFamily ε T u F G ∧ ∀ n,
      Focused (ε n) T (U T n) (S T n) (accuracy n) (rescaled u n) w b (F n) := by
  choose F hf using h.singular b
  choose G hg ha using fun n => (hf n).global (h.positive n) hT (U_gt hT n)
  exact ⟨F,G,⟨h.positive,h.limit,prepared hT hu h.limit (fun n => (hf n).toReady),hg,ha⟩,hf⟩

/-- The global continuation assertion of Remark 4, for either density option. -/
theorem global_continuation (hT : 0 < T) (hu : NS T u) (hw : Profile T w) :
    ∃ ε : ℕ → ℝ, StrictAnti ε ∧ ∀ b : Bool, ∃ F G, GlobalFamily ε T u F G ∧ ∀ n,
      Matches (ε n) T w (F n) ∧ Continued (ε n) T (F n) ∧
      if b then BoundedDensity (ε n) T w (F n) else Concentrates T (F n) := by
  obtain ⟨e,he⟩ := exists_diagonal hT hu hw
  refine ⟨e,he.decreasing,fun b => ?_⟩
  obtain ⟨A,B,hg,hf⟩ := he.global hT hu b
  exact ⟨A,B,hg,fun n => ⟨(hf n).matching,(hf n).continued,(hf n).behaviour⟩⟩

end BoltzmannBlowup.Fluid
