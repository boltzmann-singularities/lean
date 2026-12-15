module

public import BoltzmannBlowup.Fluid.UniformMoment.First
public import BoltzmannBlowup.Fluid.UniformMoment.Infinity

/-!
# Family-wide integrated estimates from uniform first derivatives

The uniform version of `eq:integrated` follows from the common
pre-focusing derivative bounds. The theorem `uniform_from_bounds`
allows the same derivative estimates to be used directly in the
current comparison of Section 6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T U B D K : ℝ} {G : ℝ → Gas}

/-- With a fixed constant for (5.3), choose a single constant for
all four bounds (5.5) and for the integrated L∞ derivative density.
Both the preparation parameter and the gas vary afterward. -/
theorem uniform_from_bounds (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hB : 0 < B) (hD : 0 ≤ D) (hG : RegularFamily ε U G) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {a c δ : ℝ} {d : Bool} {H F : Gas},
      a ∈ parameters ε → 0 < c → 0 ≤ δ → δ ≤ D →
      Pulse.Bounds ε T δ d H → Mild.Perturbation ε T U B c δ d (G a) H F →
      Classical.Regularity ε T F → UniformPerturb.Bounds ε T K (G a) H F →
      Bounds ε T U C (G a) H F := by
  obtain ⟨L,hL,hl⟩ := control hε hT.le hTU hU hB.le hD hG
  obtain ⟨N,hN,hn⟩ := density hε hT.le hK
  obtain ⟨J,hJ,hj⟩ := solution hε hT.le hTU hU hB.le hD hG hL.le hK.le
  obtain ⟨P,hP,hp⟩ := regular_phase hG
  obtain ⟨A,hA,hg⟩ := regular_dx hG
  let E := Real.exp (T / ε ^ 2)
  have hE : 0 < E := Real.exp_pos _
  let C := L + N + J + P + A + E * D + (K + E) * D
  have he := mul_nonneg hE.le hD
  have hx := mul_nonneg (add_nonneg hK.le hE.le) hD
  have hc : L ≤ C := by unfold C; linarith
  refine ⟨C, hL.trans_le hc, fun {a c δ d H F} ha hc' hδ hu hH hF hr hv => ?_⟩
  obtain ⟨h,hd⟩ := hl ha hc' hu hH hF
  have hf := hj ha hu hH hF h hv
  have h₁ := mul_le_mul_of_nonneg_left hu (add_nonneg hK.le hE.le)
  have h₂ := mul_le_mul_of_nonneg_left hu hE.le
  refine ⟨hL.trans_le hc, fun t ht => (hd t ht).widen
    (mul_le_mul_of_nonneg_right hc (phaseNorm_nonneg _ _)),
    fun t ht => (h.phase t ht).widen hc, fun t ht i => ?_, fun t ht => ?_,
    (hn hr hv).widen (by unfold C; linarith)⟩
  · have hy := attenuated hTU hδ hH hF h hv ht i
    exact ⟨(hf t ht i).widen (by unfold C; linarith),
      hy.widen (h₁.trans (by unfold C; linarith))⟩
  · have ht' : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans hTU⟩
    have hb := hp a ha t ht'
    have hs := (h.phase t ht').sub hb
    rw [sub_sub_sub_cancel_right] at hs
    have hw := (h.pulse_bound hH hF ht').widen h₂
    refine ⟨(hs.sub hw).widen (by unfold C; linarith),
      hb.widen (by unfold C; linarith), fun i => ?_⟩
    have hy := (attenuated hTU hδ hH hF h hv ht i).widen h₁
    have hz := (hg a ha t ht' i).lower (show (7:ℝ) / 4 ≤ 2 by norm_num)
    rw [dx_remainder le_rfl hG ha hTU hv.spatial ht i]
    exact ⟨(((hf t ht i).sub hz).sub hy).widen (by unfold C; linarith),
      hz.widen (by unfold C; linarith)⟩

end BoltzmannBlowup.Fluid.UniformMoment
