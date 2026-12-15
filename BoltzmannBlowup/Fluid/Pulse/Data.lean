module

public import BoltzmannBlowup.Fluid.Pulse.DerivativeSums

/-!
# Uniform data estimates for the pulse

This proves `eq:data`, together with its improvement in the bounded
density case. We impose smallness simultaneously on every truncation.
The full pulse inherits these bounds from local equality and lower
semicontinuity of the weighted phase integrals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T δ d : ℝ} {S : Packets} {N : ℕ} {b : Bool}

/-- A single choice of sufficiently late cutoff gives all low-order
bounds on every truncation. -/
theorem Packets.cut_bounds (S : Packets) (hε : 0 < ε) (T : ℝ)
    (b : Bool) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ J, Bounds ε T δ b (cut ε T S (densityPower b) N J) := by
  have hl := densityPower_lower b
  have hd := densityPower_upper b
  obtain ⟨A,_,ha⟩ := S.cut_value hε T hd (by norm_num [decayP]) (margin_value hl)
  obtain ⟨B,_,hb⟩ := S.cut_value hε T (densityPower_upper true) (by norm_num) margin_bounded
  obtain ⟨C,_,hc⟩ := S.cut_gradient hε T hl hd
  obtain ⟨D,_,he⟩ := S.cut_moment hε T hl hd
  obtain ⟨E,_,hf⟩ := S.cut_gradient_moment hε T hl hd
  filter_upwards [S.ready_from, tail_small A hδ, tail_small B hδ, tail_small C hδ,
    tail_small D hδ, tail_small E hδ] with N hN hA hB hC hD hE J
  refine ⟨cut_free _ _ _ _ _ _, hN.cut_smooth _ _ _ _, hN.cut_nonneg hε T hd _, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro t x v
    exact (ha N hN J t x v).trans (mul_le_mul_of_nonneg_right hA (narrow_pos _ _ _ _ _ _).le)
  · intro h t x v
    subst b
    exact (hb N hN J t x v).trans (mul_le_mul_of_nonneg_right hB (narrow_pos _ _ _ _ _ _).le)
  · intro i t x v
    exact (hc N hN J i t x v).trans (mul_le_mul_of_nonneg_right hC (narrow_pos _ _ _ _ _ _).le)
  · intro t
    exact ⟨(he N hN J t).1, (he N hN J t).2.trans hD⟩
  · intro i t
    exact ⟨(hf N hN J i t).1, (hf N hN J i t).2.trans hE⟩

/-- Stabilisation of the spatial coordinate derivatives, including at T. -/
theorem eventually_dx_cut (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (N : ℕ)
    (i : Fin 3) (t : ℝ) (x v : Vel) :
    ∀ᶠ J in atTop, dx (cut ε T S d N J) i t x v = dx (pulse ε T S d N) i t x v := by
  filter_upwards [eventually_cut_phase hε T S d N t (x,v)] with J hJ
  have ht : Tendsto (fun y => (y,v)) (𝓝 x) (𝓝 (x,v)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he := hJ.comp_tendsto ht
  change (fun y => cut ε T S d N J t y v) =ᶠ[𝓝 x] (fun y => pulse ε T S d N t y v) at he
  rw [dx, dx, he.fderiv_eq]

/-- All pointwise and integral estimates hold for the infinite series. -/
theorem ReadyFrom.pulse_bounds (hN : ReadyFrom S N) (hε : 0 < ε)
    (h : ∀ J, Bounds ε T δ b (cut ε T S (densityPower b) N J)) :
    Bounds ε T δ b (pulse ε T S (densityPower b) N) := by
  have hs := hN.pulse_smooth hε T (densityPower b)
  have he (t : ℝ) (x v : Vel) :
      ∀ᶠ J in atTop, cut ε T S (densityPower b) N J t x v = pulse ε T S (densityPower b) N t x v :=
    (eventually_cut_phase hε T S (densityPower b) N t (x,v)).mono fun _ hJ => hJ.eq_of_nhds
  refine ⟨pulse_free _ _ _ _ _, hs, hN.pulse_nonneg hε T (densityPower_upper b), ?_,
    ?_, ?_, ?_, ?_⟩
  · intro t x v
    obtain ⟨J,hJ⟩ := (he t x v).exists
    exact hJ.symm.trans_le ((h J).value t x v)
  · intro hb t x v
    obtain ⟨J,hJ⟩ := (he t x v).exists
    exact hJ.symm.trans_le ((h J).improved hb t x v)
  · intro i t x v
    obtain ⟨J,hJ⟩ := (eventually_dx_cut hε T S (densityPower b) N i t x v).exists
    exact (congrArg abs hJ.symm).trans_le ((h J).gradient i t x v)
  · intro t
    exact phase_limit (F := fun J => cut ε T S (densityPower b) N J t)
      (fun J => (h J).moment t) (hs t).continuous (he t)
  · intro i t
    exact phase_limit (F := fun J => dx (cut ε T S (densityPower b) N J) i t)
      (fun J => (h J).gradient_moment i t) (dx_smooth (hs t) i).continuous
      (eventually_dx_cut hε T S (densityPower b) N i t)

end BoltzmannBlowup.Fluid.Pulse
