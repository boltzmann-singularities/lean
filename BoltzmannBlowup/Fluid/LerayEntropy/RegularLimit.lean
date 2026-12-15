module

public import BoltzmannBlowup.Fluid.LerayEntropy.Leray

/-!
# Global continuation of the smooth comparison family

The comparison solution of `th:main` also extends globally by the
argument in Remark 4 of `sec:conclude`. At each stage we use the
zero-amplitude member of the thermal family through the end of the
longer parabolic slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open Parabolic BoltzmannBlowup.Fluid.Regular

variable {e : ℕ → ℝ} {T : ℝ} {u w : Field}

/-- A smooth comparison solution, together with a global continuation
that agrees with it through the entire longer slab. -/
theorem Diagonal.global_smooth (hd : Diagonal e T u w) (hT : 0 < T) (hu : NS T u) :
    ∃ F G, GlobalFamily e T u F G ∧ ∀ n, SmoothThrough (e n) T (F n) := by
  have stage : ∀ n, ∃ F G, Ready (e n) T (S T n) (accuracy n) (rescaled u n) F ∧
      SmoothThrough (e n) T F ∧ Renormalized.Global (e n) 0 G ∧ ∀ t ≤ U T n, G t = F t := by
    intro n
    obtain ⟨_,_,h⟩ := hd.construction
    obtain ⟨H,hH⟩ := h n
    have he := hd.positive n
    have ha := zero_parameter (e n)
    have hg := hH.background.toRegularFamily
    have hU := U_gt hT n
    have hU₀ := (hT.trans hU).le
    obtain ⟨_,_,hm⟩ := Moments.regular_solution he hT.le (U_le T n) le_rfl hg
    obtain ⟨c,_,hc,_,hl⟩ := hg.gaussian
    have ht := Moments.regular_trace he hU₀ le_rfl hg ha
    obtain ⟨G,hG,hag⟩ := Global.continuation he hT.le hU₀ (hm 0 ha) ht hc
      (fun t h x v => (hl 0 ha t h x v).1)
    exact ⟨H 0,G,hH.regular.1,hH.regular.2,hG,hag⟩
  choose F G hr hs hg ha using stage
  exact ⟨F,G,⟨hd.positive,hd.limit,prepared hT hu hd.limit hr,hg,ha⟩,hs⟩

end BoltzmannBlowup.Fluid
