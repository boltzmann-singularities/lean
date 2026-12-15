module

public import BoltzmannBlowup.Fluid.ExactRegular.Initial
public import BoltzmannBlowup.Fluid.Energy.Comparison
public import BoltzmannBlowup.Fluid.Energy.Restrictions

/-!
# Uniform comparison for the evolution with temperature

For `eq:approx` the heat equation removes the additional thermal
error of the static preparation. Both the squared initial discrepancy
and the squared residual are now bounded by a fixed multiple of ε².
The comparison applies on every shorter closed interval and is
uniform in the temperature parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular
open Energy

/-- Coefficient of ε² in the squared error against the corrected profile. -/
def comparisonFactor (C D V : ℝ) := C * (2 * (D + V) + (V + V ^ 2) + V)

/-- Coefficient after removing the corrector, enlarged by one for strict positivity. -/
def leadingFactor (C D V : ℝ) := 2 * (comparisonFactor C D V + V) + 1

variable {C D V B ε T S t a : ℝ} {U : Field} {θ p : ℝ → Vel → ℝ} {d g : Gas}

/-- The comparison condition holds for every sufficiently small Knudsen number. -/
theorem comparison_small (C D V : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), comparisonFactor C D V * ε^2 ≤ 1/2 := by
  have ht : Tendsto (fun ε => comparisonFactor C D V * ε^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (he.pow 2).const_mul (comparisonFactor C D V)
  exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ h => h.le

/-- The error constant in the leading-mode estimate is strictly positive. -/
theorem leadingFactor_pos (hC : 0 < C) (hD : 0 ≤ D) (hV : 0 ≤ V) :
    0 < leadingFactor C D V := by
  unfold leadingFactor comparisonFactor
  positivity

/-- Control of the full fluctuation and its discrepancy from the leading thermal mode
at each spatial point of every shorter interval of existence. -/
theorem Corrected.compare (hr : Corrected ε S B V U θ)
    (hε : 0 < ε) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hu : HydroSolution S U p) (hh : Heat S U θ) (hp : PositiveData ε d)
    (ha : a ∈ parameters ε) (hi : SmallInitial (D * ε^2) (d a) (leading U θ a 0))
    (hc : Comparison S B C) (hs : comparisonFactor C D V * ε^2 ≤ 1/2)
    (hT : T ∈ Icc 0 S) (hg : Fluctuation ε T g) (h₀ : g 0 = d a)
    (ht : t ∈ Icc 0 T) (x : Vel) :
    SquareBound volume (g t x) C ∧
    SquareBound volume (fun v => g t x v - leading U θ a t x v) (leadingFactor C D V * ε^2) := by
  obtain ⟨A,hA,hb,ha'⟩ := hr a ha
  have hI := SmallInitial.comparison ha (hT.1.trans hT.2) hu hh hp hA.1 hi hb
  rw [← h₀] at hI
  have heq : C * (2 * (D+V) * ε^2 + ε^2 * (V+V^2) + V * ε^2) =
      comparisonFactor C D V * ε^2 := by unfold comparisonFactor; ring
  have hA' := hA.mono hT.2
  have he := hc hε hT.1 hT.2 hV (by positivity) (by positivity) hg hA' hI
    (heq.le.trans hs) t ht x
  obtain ⟨_,hg'⟩ := hg.controlled
  have hl : ([] : List (Fin 3)).length ≤ 6 := by simp
  have hv := hg'.square_slice hl ht x
  have hw := hA'.1.square_slice hl ht x
  have h₁ : SquareBound volume (fun v => g t x v - A t x v) (comparisonFactor C D V * ε^2) :=
    ⟨(hv.sub hw).meas,(hv.sub hw).int,he.1.trans_eq heq⟩
  have h₂ : SquareBound volume (fun v => A t x v - leading U θ a t x v) (V * ε^2) := by
    have hlead : Continuous (leading U θ a t x) := by
      have := continuous_sqrtM
      unfold leading Expansion.lead Expansion.C
      fun_prop
    have h' := ha' t ⟨ht.1,ht.2.trans hT.2⟩ x
    exact ⟨hw.meas.sub hlead.measurable,h'.1,h'.2⟩
  refine ⟨hv.widen he.2,?_⟩
  have hb' : 2 * (comparisonFactor C D V * ε^2 + V * ε^2) ≤ leadingFactor C D V * ε^2 := by
    unfold leadingFactor
    linarith only [sq_nonneg ε]
  simpa only [sub_add_sub_cancel] using (h₁.add h₂).widen hb'

end BoltzmannBlowup.Fluid.Thermal
