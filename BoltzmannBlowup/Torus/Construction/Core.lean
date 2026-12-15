module

public import BoltzmannBlowup.Torus.Construction.Breakdown
public import BoltzmannBlowup.Torus.Construction.Equation

/-!
# Construction through the focusing time and the singularity

Section 2 (`sec:core`) and §3.4 of the periodic paper in one statement. For
every amplitude `0 < ε ≤ ε₀` there is a periodic, non-negative, jointly
measurable solution of the integrated equation `eq:boltz` (1.1) with datum
`eq:data` (1.2) on every characteristic of `[0,2]`, with the gain and the loss
separately integrable. It satisfies the sandwich `eq:sandwich` (2.8). As
`t ↑ 1` the density at the origin tends to `+∞` and the right side of (1.1)
at the origin tends to `-∞`, the two limits of `eq:sing` (1.3).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- Section 2 and the singularity `eq:sing` (1.3): for small amplitude a periodic
solution of the integrated equation on every characteristic of `[0,2]` with
the sandwich `eq:sandwich` (2.8), whose density at the origin tends to `+∞` and
whose collision term at the origin tends to `-∞` as `t ↑ 1`. -/
theorem focusing_through_one : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : ℝ, 0 < d → d ≤ ε₀ → ∃ f : Gas,
      BorelGas f ∧ Periodic f ∧
      (∀ z : Vel × Vel, MildLine d 2 f z) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
        0 ≤ f t x v ∧ f t x v ≤ 2 * d * W t x v ∧
        Real.exp (-(C * d)) * free d t x v ≤ f t x v ∧
        f t x v ≤ free d t x v + C * d ^ 2 * P v) ∧
      Tendsto (fun t => ρ f t 0) (𝓝[<] 1) atTop ∧
      Tendsto (fun t => collisionRhs κ f t 0 0) (𝓝[<] 1) atBot := by
  obtain ⟨Cρ, Cg, hCρ, hCg, hω⟩ := W_lineWeight
  obtain ⟨ε₀, hε₀, C, hC, hcon⟩ := focusing_construction
  refine ⟨ε₀, hε₀, C, hC, fun d hd hds => ?_⟩
  obtain ⟨f, hb, hfix, hper, hbd, -⟩ := hcon d hd hds
  have hbd' : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v ∧ f t x v ≤ 2 * d * W t x v ∧
      Real.exp (-(C * d)) * free d t x v ≤ f t x v :=
    fun t ht x v => ⟨(hbd t ht x v).1, (hbd t ht x v).2.1, (hbd t ht x v).2.2.1⟩
  have hlines (z : Vel × Vel) : MildLine d 2 f z := by
    obtain ⟨h1, h2, h3, h4⟩ := slab_mild_line hω (datum_continuous d)
      (fun x v => ⟨(datum_pos hd x v).le, datum_le_W hd.le x v⟩) hd hb hfix
      (fun t ht x v => ⟨(hbd t ht x v).1, (hbd t ht x v).2.1⟩) z.1 z.2
    exact ⟨h1, h2, h3, h4⟩
  have hrhs := collisionRhs_origin_atBot hd hC hb hbd'
  refine ⟨f, hb, hper, hlines, hbd, ?_, hrhs⟩
  obtain ⟨CW, hCW, hden⟩ := density_estimate
  refine density_tendsto_atTop hd (Real.exp_pos (-(C * d))) (fun t ht w => ?_) (fun t ht => ?_)
  · exact (hbd' t ⟨ht.1, by linarith [ht.2]⟩ 0 w).2.2
  · have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
    have hm : Measurable (f t 0) := hb.comp (by fun_prop : Measurable (fun w : Vel => (t, (0 : Vel), w)))
    have hfin : ∫⁻ w, ENNReal.ofReal (2 * d * W t 0 w) < ⊤ := by
      have h := hden t ht2 (ne_of_lt ht.2) 0
      calc ∫⁻ w, ENNReal.ofReal (2 * d * W t 0 w)
          = ∫⁻ w, ENNReal.ofReal (2 * d) * ENNReal.ofReal (W t 0 w) := by
            refine lintegral_congr fun w => ?_
            rw [ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (2 * d) * ∫⁻ w, ENNReal.ofReal (W t 0 w) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_iff_ofReal ?_).mpr ?_
    · exact Eventually.of_forall fun w => (hbd t ht2 0 w).1
    · exact (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hbd t ht2 0 w).2.1).trans_lt hfin

end BoltzmannBlowup.Torus
