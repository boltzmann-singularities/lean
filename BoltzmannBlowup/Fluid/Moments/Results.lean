module

public import BoltzmannBlowup.Fluid.Moments.Pulse

/-!
# Integrated bounds and entropy for the perturbed gas

This concludes the moments and entropy argument of §5. The theorem
`perturbation` gives the strong trace and entropy identity in
`th:main` (i), propagation of the full perturbation moment, and
`eq:integrated` once the spatial estimates are available. The
regular solution has its own version `regular_trace`, and the
initial perturbation costs are controlled by `gap_small`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open BoltzmannBlowup.Fluid.Regular

variable {ε T U V B c D a δ : ℝ} {G : ℝ → Gas} {H F : Gas} {b : Bool}

/-- Differentiating the decomposition into the background, pulse and remainder. -/
theorem dx_remainder (hUV : U ≤ V) (hG : RegularFamily ε V G) (ha : a ∈ parameters ε)
    (hTU : T ≤ U) (hs : Spatial ε T F (Mild.pulse ε T H F))
    {t : ℝ} (ht : t ∈ Ico 0 T) (i : Fin 3) :
    Pulse.dx (Mild.remainder ε T (G a) H F) i t =
      Pulse.dx F i t - Pulse.dx (G a) i t - Pulse.dx (Mild.pulse ε T H F) i t := by
  have htv : t ∈ Icc 0 V := ⟨ht.1, ht.2.le.trans (hTU.trans hUV)⟩
  funext x v
  have hg := space_differentiable (hG.phase a ha t htv) x v
  obtain ⟨hf,hp⟩ := hs.differentiable t ht x v
  have hh := (hf.hasFDerivAt.sub hg.hasFDerivAt).sub hp.hasFDerivAt
  exact congrArg (fun L : Vel →L[ℝ] ℝ => L (axis i)) hh.fderiv

/-- The four uniform estimates in (5.5). -/
theorem integrated (hTU : T ≤ U) (hUV : U ≤ V)
    (hG : RegularFamily ε V G) (ha : a ∈ parameters ε)
    (hδ : 0 ≤ δ) (hH : Pulse.Bounds ε T δ b H)
    (hF : Mild.Perturbation ε T U B c δ b (G a) H F)
    (h : Control ε T U B c D F) (hs : Spatial ε T F (Mild.pulse ε T H F)) :
    Integrated T (G a) (Mild.remainder ε T (G a) H F) := by
  obtain ⟨L,hL,hm⟩ := increment_mass h hTU hs
  obtain ⟨J,hJ,hj⟩ := initial_increment hG ha (h.endpoint.trans hUV) hδ hH hF.initial
  obtain ⟨K,hK,hk⟩ := h.dx_bound hTU hs hL hm hJ hj
  obtain ⟨P,hP,hp⟩ := h.pulse_dx hTU hL hm hδ hH hF hs
  obtain ⟨A,hA,hg⟩ := regular_phase hG
  obtain ⟨W,hW,hw⟩ := regular_dx hG
  have hD := h.nonneg
  have he := mul_nonneg (Real.exp_pos (T / ε^2)).le hδ
  refine ⟨1 + D + A + Real.exp (T/ε^2) * δ + K + P + W, by positivity, fun t ht => ?_⟩
  have htu : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans hTU⟩
  have htv := Icc_subset_Icc le_rfl hUV htu
  have hb := hg a ha t htv
  have hl := (h.phase t htu).sub hb
  rw [sub_sub_sub_cancel_right] at hl
  refine ⟨(hl.sub (h.pulse_bound hH hF htu)).widen (by linarith),
    hb.widen (by linarith), fun i => ?_⟩
  have hd := (hw a ha t htv i).lower (show (7:ℝ)/4 ≤ 2 by norm_num)
  rw [dx_remainder hUV hG ha hTU hs ht i]
  exact ⟨(((hk t ht i).sub hd).sub (hp t ht i)).widen (by linarith),
    hd.widen (by linarith)⟩

/-- Trace, entropy, propagation of the perturbation norm, and the global
integrated bounds for the remainder and background. -/
theorem perturbation (hε : 0 < ε) (hT : 0 ≤ T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hUV : U ≤ V) (hG : RegularFamily ε V G) (ha : a ∈ parameters ε)
    (hB : 0 < B) (hc : 0 < c) (hδ : 0 < δ) (hH : Pulse.Bounds ε T δ b H)
    (hF : Mild.Perturbation ε T U B c δ b (G a) H F) :
    Trace ε U F ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 U, Bound 2 (F t - G a t) (C * phaseNorm 2 (F 0 - G a 0))) ∧
    (Spatial ε T F (Mild.pulse ε T H F) →
      Integrated T (G a) (Mild.remainder ε T (G a) H F)) := by
  obtain ⟨⟨D,h⟩,he⟩ := perturbation_control hε hT hTU hU hUV hG ha hB hc hH hF
  exact ⟨h.trace, he, integrated hTU hUV hG ha hδ.le hH hF h⟩

end BoltzmannBlowup.Fluid.Moments
