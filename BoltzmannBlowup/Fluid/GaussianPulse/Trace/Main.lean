module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Across
public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Continuation

/-!
# Central moment laws for the Gaussian construction

The free pulse of `eq:pulse` has exact time laws at every real
moment order. The specific gases chosen with `eq:datum` inherit
the terminal threshold and the time laws through order one, with
a sharp time cusp for the concentrating solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {S : Packets} {ε T : ℝ}

/-- Full real-order classification for the free Gaussian pulse, including
the two critical logarithmic laws and the terminal integral criterion. -/
theorem moment_laws (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ m : ℝ, 0 ≤ m →
      Trace.OrderLaw T (exponent b) m (series ε T S (exponent b) N) := by
  filter_upwards [Tail.eventually_controls hS (exponent_upper b)] with N hN m hm
  exact Trace.order_law hN hε T hm

/-- All growing natural moments obey power laws, with a change in
exponent formula between orders 45 and 46. -/
theorem moment_rates (hS : Slow S) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ j : ℕ, 0 < j ∨ b = false →
      FocusTrace.Law T (Trace.naturalPower b j)
        (FocusTrace.moment j (series ε T S (exponent b) N)) := by
  filter_upwards [moment_laws hS hε T b] with N hN j hj
  exact (hN _ (Nat.cast_nonneg j)).natural hj

/-- Direct transfer to every perturbation constructed with a sufficiently
late cutoff. Only the initial datum, positivity and mild equation are used. -/
theorem perturbed_rates (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (b : Bool) :
    ∀ᶠ N in atTop, ∀ {U B c δ a : ℝ} {G : ℝ → Gas} {F : Gas}, T ≤ U →
      Regular.RegularFamily ε U G → a ∈ Regular.parameters ε → 0 ≤ B →
      Mild.Perturbation ε T U B c δ b (G a) (series ε T S (exponent b) N) F →
      Trace.Rates T b (series ε T S (exponent b) N) F := by
  filter_upwards [Tail.eventually_controls hS (exponent_upper b)] with N hN
  intro U B c δ a G F hU hG ha hB hf
  exact Trace.rates hN hε hT hU hG ha hB hf.toSolution hf.positive hf.initial

variable {e : ℕ → ℝ} {u w : Field} {ψ : Vel → ℝ} {P : Packets}
    {R : ℕ → ℝ → Gas} {F : Bool → ℕ → Gas}

/-- Every selected gas has the sharp moment rates for its own initial
data, at every scale and on both branches. -/
theorem ChosenFamilies.moment_rates (h : ChosenFamilies e T u w ψ P R F)
    (hT : 0 < T) (n : ℕ) (he : 0 < e n) (b : Bool) :
    ∃ a δ N, SelectedDatum (e n) T u ψ P n (R n) b (F b n) a δ N ∧
      Trace.Rates T b (series (e n) T P (exponent b) N) (F b n) := by
  obtain ⟨a,δ,N,hd⟩ := h.datum b n
  exact ⟨a,δ,N,hd,Trace.selected he hT (h.scale n) (h.realized b n) hd⟩

/-- Explicit laws for the two lowest natural moments and the signed
time derivative and increment of the concentrating solution. -/
theorem ChosenFamilies.central (h : ChosenFamilies e T u w ψ P R F)
    (hT : 0 < T) (n : ℕ) (he : 0 < e n) :
    (∀ b : Bool, FocusTrace.Law T (if b then 387/742 else 783/1484)
      (FocusTrace.moment 1 (F b n))) ∧
    FocusTrace.Law T (3/1484) (fun t => rho (F false n) t 0) ∧
    FocusTrace.Law T (3/1484) (fun t => -deriv (fun s => F false n s 0 0) t) ∧
    Tendsto (fun t => -deriv (fun s => F false n s 0 0) t / rho (F false n) t 0)
      (𝓝[<] T) (𝓝 (F false n T 0 0 / (e n)^2)) ∧
    FocusTrace.Cusp T (1481/1484) (fun t => F false n t 0 0) := by
  constructor
  · intro b
    obtain ⟨_,_,_,_,hr⟩ := h.moment_rates hT n he b
    exact hr.speed
  obtain ⟨_,_,_,_,hr⟩ := h.moment_rates hT n he false
  obtain ⟨_,B,c,hB,hc,hf,hl⟩ := (h.realized false n).extended
  have hU := (Parabolic.U_gt hT n).le
  have hp := (mul_pos hc (thermalTail_pos c 0)).trans_le (hl T ⟨hT.le,hU⟩ 0 0)
  exact ⟨hr.density,hr.loss he hT hU hB.le hf hp,
    hr.loss_ratio hT hU hB.le hf,hr.cusp he hT hU hB.le hf hp⟩

/-- At positive focus times the real-order laws for the free pulse
hold with the absolute time distance on both sides. -/
theorem moment_across (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (b : Bool) :
    ∀ᶠ N in atTop, ∀ m : ℝ, 0 ≤ m →
      Trace.Across T (exponent b) m (series ε T S (exponent b) N) := by
  filter_upwards [Tail.eventually_controls hS (exponent_upper b)] with N hN m hm
  exact Trace.across hT zero_lt_one (Trace.order_law hN hε T hm)
    (Trace.free_after hN hε T zero_lt_one hm)

/-- On the mild continuation of Remark 3 every selected gas obeys the
same real-order laws below order 3/2 on both sides of the focus. -/
theorem ChosenFamilies.moment_across (h : ChosenFamilies e T u w ψ P R F)
    (hT : 0 < T) (n : ℕ) (he : 0 < e n) (b : Bool) :
    ∀ m : ℝ, 0 ≤ m → m < 3/2 → Trace.Across T (exponent b) m (F b n) := by
  obtain ⟨_,_,_,hd,hl⟩ := h.moment_rates hT n he b
  have hr := Trace.selected_after he hT (h.scale n) (h.realized b n) hd
  intro m hm hm'
  exact Trace.across hT (sub_pos.mpr (Parabolic.U_gt hT n))
    (hl.low m hm hm') (hr.low m hm hm')

end BoltzmannBlowup.Fluid.GaussianPulse
