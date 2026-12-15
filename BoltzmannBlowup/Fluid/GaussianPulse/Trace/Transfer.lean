module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Integral

/-!
# Sharp rates for the nonlinear Gaussian perturbation

The decomposition `eq:split` preserves the entire free moment law
below order 3/2. For larger orders retention of the free pulse
still transfers lower bounds on extended nonnegative integrals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {T m : ℝ} {H F : Gas}

/-- Logarithmic growth survives an integrable remainder, even in the
presence of a common inverse time power. -/
theorem Linked.logarithm (h : Linked T m H F) (hT : 0 < T)
    (hi : ∀ t ∈ Ico 0 T, Integrable (weighted m H t))
    {p : ℕ} (hL : LogLaw T p (moment m H)) : LogLaw T p (moment m F) := by
  obtain ⟨c,hc,A,hA,D,hD,hh⟩ := h.compare
  obtain ⟨d,hd,K,hK,hb⟩ := hL
  refine ⟨c*d,mul_pos hc hd,A*K+D,by positivity,?_⟩
  filter_upwards [eventually_before hT,hb,(count_top T).eventually (eventually_ge_atTop 1),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (sub_lt_self T zero_lt_one))]
    with t ht hs hl ht'
  have hτ := sub_pos.mpr ht.2
  have hτ' : T-t ≤ 1 := by linarith only [ht']
  have hp := (pow_pos hτ p).le
  obtain ⟨hx,hy⟩ := hh t ⟨ht.1,ht.2.le⟩ (hi t ht)
  constructor
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hs.1 hc.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hx hp
  · refine (mul_le_mul_of_nonneg_left hy hp).trans ?_
    rw [mul_add,mul_left_comm,add_mul,mul_assoc A, mul_comm _ D]
    exact add_le_add (mul_le_mul_of_nonneg_left hs.2 hA.le)
      (mul_le_mul_of_nonneg_left ((pow_le_one₀ hτ.le hτ').trans hl) hD)

/-- The entire classification at a fixed order transfers as long as
the error is uniformly integrable with this velocity weight. -/
theorem Linked.order (h : Linked T m H F) (hT : 0 < T)
    {d : ℝ} (ho : OrderLaw T d m H)
    (hd : ∀ t v, weighted m H t v ≤ 4 * weighted m H T v) : OrderLaw T d m F := by
  refine ⟨fun t ht => h.finite ⟨ht.1,ht.2.le⟩ (ho.finite t ht),?_,
    fun hg => h.infinite hT (ho.terminal hg),?_,
    fun h₁ => h.logarithm hT ho.finite (ho.first h₁),
    fun h₂ => h.logarithm hT ho.finite (ho.second h₂)⟩
  · intro hg
    obtain ⟨hi,_,hp⟩ := ho.bounded hg
    exact h.bounded hT hi hp hd
  · intro hg hh
    obtain ⟨c,hc,A,hA,D,hD,hx⟩ := h.compare
    refine (ho.powers hg hh).transfer (D := D) hc hA ?_
    filter_upwards [eventually_before hT] with t ht
    obtain ⟨hl,hu⟩ := hx t ⟨ht.1,ht.2.le⟩ (ho.finite t ht)
    exact ⟨(sub_le_self _ hD).trans hl,hu⟩

/-- A lower bound in extended moments, with no upper restriction on the order. -/
theorem Comparison.all_lower (h : Comparison T H F) :
    ∃ c > (0:ℝ), ∀ m t, t ∈ Icc 0 T →
      ENNReal.ofReal c * (∫⁻ v, ENNReal.ofReal (weighted m H t v)) ≤
        ∫⁻ v, ENNReal.ofReal (weighted m F t v) := by
  obtain ⟨c,hc,hl⟩ := h.lower
  exact ⟨c,hc,fun m t ht => retained_integral hc (hl t ht) m⟩

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
