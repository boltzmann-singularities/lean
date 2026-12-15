module

public import BoltzmannBlowup.Fluid.Global.Integrated
public import BoltzmannBlowup.Fluid.CostBound.Main
public import BoltzmannBlowup.Fluid.Averaging.Capped

/-!
# Compactness of the logarithmic comparison along subsequences

Remark 4 (`sec:conclude`). On any fixed box the contribution from finite
velocity tests is compact by the averaging lemma, while the remaining
terms can be made uniformly small using the total budget.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

open Averaging

variable {ε U R V : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas}

namespace Approximation

/-- An infinite subfamily with uniformly small comparison costs on a
prescribed box. We do not require an a priori pointwise bound on the
mass of the family. -/
theorem compactCosts (h : Approximation ε f a F) : CompactCosts a F := by
  intro U R V η hU hR _hV hη σ hσ
  let μ := box U R
  let : IsFiniteMeasure μ := box_finite U R
  obtain ⟨K,hK,hk⟩ := h.integrated_budget hU.le
  let W := K + K + μ.real univ
  have hW : 0 < W := by unfold W; positivity
  let d := η/2/W
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨B,hB,S,C,hC,hS,ht⟩ := costBall_le V hd
  let G : ℕ → Gas := fun i t x v => Renormalized.trunc B (F i t x v)
  have hg : FlightFamily (fun _ => ε) G := capped_family h hB h.log_bound
  obtain ⟨τ,hτ,ha⟩ := hg.finite h.knudsen hU hR S hS σ
  obtain ⟨N,hN⟩ := ha (η/2/C) (by positivity)
  have hm : Tendsto (fun i => a (σ (τ i))) atTop atTop :=
    h.threshold.comp (hσ.comp hτ).tendsto_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hm.eventually (eventually_ge_atTop C))
  refine ⟨τ,hτ,max N M,fun i hi j hj => ?_⟩
  obtain ⟨hi,hi'⟩ := max_le_iff.mp hi
  obtain ⟨hj,hj'⟩ := max_le_iff.mp hj
  let k := σ (τ i)
  let l := σ (τ j)
  let D (ψ : Vel → ℝ) (z : ST) := |average ψ (G k) z - average ψ (G l) z|
  have hD (ψ) (hψ : ψ ∈ S) : Integrable (D ψ) μ := by
    have hI := hg.average_integrable hU hR (hS ψ hψ).1 (hS ψ hψ).2
    exact ((hI k).sub (hI l)).abs
  have hE : Integrable (fun z => ∑ ψ ∈ S, D ψ z) μ := integrable_finsetSum _ hD
  let b (i : ℕ) (z : ST) := budget (a i) (F i z.1 z.2)
  have hi₁ : Integrable (b k) μ := (hk _ _).1
  have hi₂ : Integrable (b l) μ := (hk _ _).1
  have hi₃ := integrable_const (μ := μ) (1:ℝ)
  have hb := ((hi₁.add hi₂).add hi₃).const_mul d

  refine (integral_mono_of_nonneg ?_ (hb.add (hE.const_mul C)) ?_).trans ?_
  · filter_upwards [box_times U R] with z hz
    exact integral_nonneg (cost_nonneg (h.velocity k hz.1 z.2).nonneg
      (h.velocity l hz.1 z.2).nonneg _ _)
  · filter_upwards [box_times U R] with z hz
    exact ht (hM _ hi') (hM _ hj') (h.velocity k hz.1 z.2) (h.velocity l hz.1 z.2)
  rw [integral_add' hb (hE.const_mul C),integral_const_mul,integral_const_mul,
    integral_add' (hi₁.add hi₂) hi₃,integral_add' hi₁ hi₂,integral_const,smul_eq_mul,mul_one,
    integral_finsetSum _ hD]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (hk k R).2 (hk l R).2) le_rfl) hd.le)
    (mul_le_mul_of_nonneg_left (hN i hi j hj) hC.le)).trans_eq ?_
  change d * W + C * (η/2/C) = η
  rw [mul_div_cancel₀ _ hC.ne']
  exact (congrArg (· + η/2) (div_mul_cancel₀ _ hW.ne')).trans (add_halves η)

end Approximation

end Global

end BoltzmannBlowup.Fluid
