module

public import BoltzmannBlowup.Fluid.GaussianPulse.Convergence
public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Current
public import BoltzmannBlowup.Fluid.Pulse.Matching

/-!
# Prescription by the full incoming Gaussian pulse

Equation (3.5) (`eq:free`). At fixed Knudsen number, the entire current
converges in the rescaled space on approach to the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {ε T : ℝ} {S : Packets} {u : Field}

/-- The full series has a current in X at each earlier time. At the
parabolic scale its distance in X from the prescribed field tends to zero. -/
theorem matching (hS : Slow S) (htrack : Tracks T u S) (hε : 0 < ε) (hT : 0 < T)
    (hu : Profile T u) (b : Bool) :
    ∀ᶠ N in atTop, (∀ t < T, MemX (current ε (series ε T S (exponent b) N) t)) ∧
      Tendsto (fun t => xNorm
        (rescale (ell T t) (current ε (series ε T S (exponent b) N) t - u t)))
          (𝓝[<] T) (𝓝 0) := by
  obtain ⟨e,A,B,he,hA,hB,h⟩ := error_bound hS htrack hε hT hu (exponent_lower b)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.and (eventually_scale hT))
  filter_upwards [current_series hS hε T (exponent_upper b),current_smooth hS hε T b,
    eventually_ge_atTop M] with N hv hd hn
  have bound {t a C : ℝ} (ht : t < T)
      (hb : ∀ᶠ J in atTop, ∑ k ∈ Finset.range J, currentCost T e A B t (N+k) ≤ C)
      (ha : ∀ᶠ J in atTop, ∑ k ∈ Finset.range J, χ (clock T t (N+k)) = a) :
      MemX (current ε (series ε T S (exponent b) N) t) ∧
      xNorm (rescale (ell T t) (current ε (series ε T S (exponent b) N) t - a • u t)) ≤ 4*C := by
    obtain ⟨hm,hq,hs⟩ := error_limit
      (v := fun k => current ε (shell ε T S (exponent b) (N+k)) t)
      (r := fun k => χ (clock T t (N+k))) (f := fun k => currentCost T e A B t (N+k))
      (Real.sqrt_pos.mpr (ell_pos ht)) (hd t ht).1 (hv t ht) (hd t ht).2
      (fun k => profile_piece hu (hM _ (hn.trans (Nat.le_add_right N k))).2 t)
      (fun k => (hM _ (hn.trans (Nat.le_add_right N k))).1 t ht) hb ha
    rw [xNorm_rescale hq (ell_pos ht)]
    exact ⟨hm,hs⟩
  constructor
  · intro t ht
    obtain ⟨a,ha⟩ := eventually_χ_sum ht N
    obtain ⟨C,hc⟩ := currentCost_bounded ht N he hA hB
    exact (bound ht (Eventually.of_forall hc) ha).1
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [self_mem_nhdsWithin,χ_sum T N,
    currentCost_small T N he A hB (δ/8) (by positivity)] with t ht hχ hc
  have hh := (bound ht hc hχ).2
  rw [one_smul] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (xNorm_nonneg _)]
  exact hh.trans_lt (by linarith)

end BoltzmannBlowup.Fluid.GaussianPulse
