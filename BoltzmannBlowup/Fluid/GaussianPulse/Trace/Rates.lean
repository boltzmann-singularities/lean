module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Transfer

/-!
# Rates and terminal thresholds for an actual Gaussian perturbation

At the focus of `eq:pulse`, the nonlinear gas obtained from
`eq:datum` retains the exact terminal divergence threshold. The
two lowest natural moments have explicit leading powers.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {T m : ℝ} {H F : Gas}
variable {S : Packets} {N : ℕ} {ε U B a : ℝ} {b : Bool} {G : ℝ → Gas}

/-- The real-order central moment conclusions valid for the nonlinear
solution, including all high-order lower bounds in extended moments. -/
structure Rates (T : ℝ) (b : Bool) (H F : Gas) : Prop where
  /-- All free velocity moments. -/
  free : ∀ m, 0 ≤ m → OrderLaw T (exponent b) m H
  /-- The orders where the nonlinear error is uniformly integrable. -/
  low : ∀ m, 0 ≤ m → m < 3/2 → OrderLaw T (exponent b) m F
  /-- Uniform lower bound for all extended moments. -/
  retained : ∃ c > (0:ℝ), ∀ m t, t ∈ Icc 0 T →
    ENNReal.ofReal c * (∫⁻ v, ENNReal.ofReal (weighted m H t v)) ≤
      ∫⁻ v, ENNReal.ofReal (weighted m F t v)

/-- Pass from comparisons on a closed time interval to the rate
classification. This also applies after reversing the time variable. -/
theorem rates_of_comparison (hN : Tail.Controls S (exponent b) N)
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (h : Comparison T (series ε T S (exponent b) N) F)
    (hf : Mild.Joint (Icc 0 U) F) (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v) :
    Rates T b (series ε T S (exponent b) N) F :=
  ⟨fun _ => order_law hN hε T,
    fun _ hm hm' => (h.linked hT hU hf hp hm hm').order hT (order_law hN hε T hm)
      (dominated hN hε T _),h.all_lower⟩

/-- All rates on the same gas as in the mild construction. -/
theorem rates (hN : Tail.Controls S (exponent b) N) (hε : 0 < ε) (hT : 0 < T)
    (hU : T ≤ U) (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 ≤ B) (hf : Mild.Solution ε T U B F)
    (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v)
    (hi : Mild.Initial ε T (G a) (series ε T S (exponent b) N) F) :
    Rates T b (series ε T S (exponent b) N) F := by
  have h := compare_initial hε hT hU hG ha hB hf hp (series_free _ _ _ _ _) hi
  exact rates_of_comparison hN hε hT hU h hf.continuous hp

/-- Exact terminal divergence for the nonlinear gas at every real order.
The uniform error estimate is only needed below the first threshold. -/
theorem Rates.terminal (h : Rates T b H F) (hT : 0 < T) (hm : 0 ≤ m) :
    (∫⁻ v, ENNReal.ofReal (weighted m F T v)) = ⊤ ↔ 0 ≤ growth (exponent b) m := by
  constructor
  · intro hi
    by_contra! hg
    have hm' : m < 3/2 := by
      have he := exponent_upper b
      norm_num [growth,velocityPower,speedPower] at hg
      linarith
    have hf := ((h.low m hm hm').bounded hg).1
    exact (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hf.hasFiniteIntegral).ne hi
  · intro hg
    obtain ⟨c,hc,hl⟩ := h.retained
    have he := ENNReal.mul_eq_top.mpr (Or.inl
      ⟨ENNReal.ofReal_ne_zero_iff.mpr hc,(h.free m hm).terminal hg⟩)
    exact top_le_iff.mp (he.ge.trans (hl m T ⟨hT.le,le_rfl⟩))

/-- The first absolute moment diverges with an explicit rate on both branches. -/
theorem Rates.speed (h : Rates T b H F) :
    FocusTrace.Law T (if b then 387/742 else 783/1484) (FocusTrace.moment 1 F) := by
  have hs := (h.low (1:ℕ) (by norm_num) (by norm_num)).natural (Or.inl zero_lt_one)
  cases b
  · exact low_orders.2.1 ▸ hs
  · exact low_orders.2.2 ▸ hs

/-- Density has the printed exponent in the concentrating branch. -/
theorem Rates.density (h : Rates T false H F) :
    FocusTrace.Law T (3/1484) (fun t => rho F t 0) := by
  rw [← funext (FocusTrace.moment_zero F),← low_orders.1]
  exact (h.low (0:ℕ) (by norm_num) (by norm_num)).natural (Or.inr rfl)

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
