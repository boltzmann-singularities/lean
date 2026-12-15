module

public import BoltzmannBlowup.Fluid.GaussianPulse.Continuation.Families
public import BoltzmannBlowup.Fluid.Global.Family

/-!
# Continuation of the chosen Gaussian families

In Remark 4 (`sec:conclude`), `ChosenFamilies.extend` restarts all
three solutions at the end of the same longer slab. The estimate
`SelectedDatum.transfer` preserves every choice made in (5.1),
including the quantitative comparison on the shorter interval.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Parabolic Pulse
open BoltzmannBlowup.Fluid.Regular

variable {e : ℕ → ℝ} {ε T : ℝ} {u w : Field} {ψ : Vel → ℝ} {P : Packets}
    {n : ℕ} {b : Bool} {H K : Gas} {B : ℝ → Gas}
    {R : ℕ → ℝ → Gas} {F : Bool → ℕ → Gas}

/-- The continuation preserves the exact thermal amplitude, pulse and
starting index of a singular solution. -/
theorem SelectedDatum.transfer {a δ : ℝ} {N : ℕ}
    (h : SelectedDatum ε T u ψ P n B b H a δ N) (hT : 0 < T)
    (hk : ∀ t ≤ U T n, K t = H t) : SelectedDatum ε T u ψ P n B b K a δ N := by
  have hz := hk 0 (hT.trans (U_gt hT n)).le
  refine ⟨h.parameter,h.tolerance,h.cutoff,?_,h.zero,h.series_data,h.segment_data,
    h.truncations.transfer hT (U_gt hT n).le hk,?_⟩
  · refine ⟨by rw [hz]; exact h.small.phase_cost, by rw [hz]; exact h.small.entropy_cost,
      fun t ht x => ?_⟩
    rw [hk t (ht.2.trans ((S_lt hT n).trans (U_gt hT n)).le)]
    exact h.small.local_cost t ht x
  · rw [hz]
    exact h.initial

/-- Extend a prescribed singular gas without changing any point of its
longer mild slab. -/
theorem Realization.global {V s d : ℝ} (h : Realization ε T V s d u w b H)
    (he : 0 < ε) (hT : 0 < T) (hV : T < V) :
    ∃ K : Gas, Renormalized.Global ε 0 K ∧ ∀ t ≤ V, K t = H t := by
  obtain ⟨ht,_,_,_,hc,hF,hl⟩ := h.extended
  exact Global.continuation he hT.le (hT.trans hV).le hF ht hc hl

/-- Extend the zero-amplitude comparison member of the selected
background, retaining its entire longer interval of smoothness. -/
theorem AtScale.global_regular (h : AtScale ε T u w ψ P n B) (he : 0 < ε) (hT : 0 < T) :
    ∃ K : Gas, Renormalized.Global ε 0 K ∧ ∀ t ≤ U T n, K t = B 0 t := by
  have ha := zero_parameter ε
  have hg := h.background.toRegularFamily
  have hU := (hT.trans (U_gt hT n)).le
  obtain ⟨_,_,hm⟩ := Moments.regular_solution he hT.le (U_le T n) le_rfl hg
  obtain ⟨c,_,hc,_,hl⟩ := hg.gaussian
  exact Global.continuation he hT.le hU (hm 0 ha)
    (Moments.regular_trace he hU le_rfl hg ha) hc (fun t ht x v => (hl 0 ha t ht x v).1)

/-- Global solutions extending the three already fixed families.
Preparation is taken from the corresponding local gases. -/
theorem ChosenFamilies.extend (h : ChosenFamilies e T u w ψ P R F)
    (hs : Selection e T u w) (hT : 0 < T) (hu : NS T u) :
    ∃ G : Bool → ℕ → Gas, ∃ L : ℕ → Gas,
      (∀ b, GlobalFamily e T u (F b) (G b)) ∧
      GlobalFamily e T u (fun n => R n 0) L := by
  choose G hg ha using fun b n => (h.realized b n).global (hs.positive n) hT (U_gt hT n)
  choose L hl hb using fun n => (h.scale n).global_regular (hs.positive n) hT
  exact ⟨G,L,fun b => ⟨hs.positive,hs.limit,
      Fluid.prepared hT hu hs.limit (fun n => (h.realized b n).toReady),hg b,ha b⟩,
    hs.positive,hs.limit,Fluid.prepared hT hu hs.limit (fun n => (h.scale n).regular.1),hl,hb⟩

end BoltzmannBlowup.Fluid.GaussianPulse
