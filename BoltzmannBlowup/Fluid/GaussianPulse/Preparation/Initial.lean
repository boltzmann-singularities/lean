module

public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Bounds
public import BoltzmannBlowup.Fluid.Classical.Data
public import BoltzmannBlowup.Fluid.Statement

/-!
# Positivity and regularity of the Gaussian initial population

For Theorem 1, `th:main`, and the compensated datum (5.1), `eq:datum`,
`initial_data` transfers the ordinary estimates on the Gaussian pulse
directly to the full population and each upper truncation. Local rapid
decay follows from the Gaussian bounds on spatial balls.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse

variable {ε T c : ℝ} {S : Packets} {F G H : Gas}

private theorem combine_initial (hG : Initial G) (hc : 0 ≤ c)
    (hi : ∀ x v, F 0 x v = G 0 x v + c * H 0 x v) (hp : ∀ x v, 0 ≤ H 0 x v)
    (hs : ContDiff ℝ ∞ (Function.uncurry (H 0)))
    (hb : ∀ m : ℕ, m ≤ 3 → ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      ‖iteratedFDeriv ℝ m (Function.uncurry (H 0)) z‖ ≤ C)
    (hr : ∀ m k : ℕ, ∀ R : ℝ, ∃ C : ℝ, ∀ x v : Vel, ‖x‖ ≤ R →
      bracket v ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry (H 0)) (x,v)‖ ≤ C) :
    Initial F := by
  have he : Function.uncurry (F 0) = fun z : Phase =>
      Function.uncurry (G 0) z + c * Function.uncurry (H 0) z := funext fun z => hi z.1 z.2
  refine ⟨fun x v => ?_,by rw [he]; exact hG.smooth.add (hs.const_smul c),?_,?_⟩
  · rw [hi]
    exact add_pos_of_pos_of_nonneg (hG.positive x v) (mul_nonneg hc (hp x v))
  · intro m hm
    obtain ⟨D,hD⟩ := hG.bounded m hm
    obtain ⟨E,_,hE⟩ := hb m hm
    rw [he]
    exact ⟨D+c*E,fun z => (Classical.sum_derivative hG.smooth hs hc z m).trans
      (add_le_add (hD z) (mul_le_mul_of_nonneg_left (hE z) hc))⟩
  · intro m k R
    obtain ⟨D,hD⟩ := hG.rapid m k R
    obtain ⟨E,hE⟩ := hr m k R
    rw [he]
    refine ⟨D+c*E,fun x v hx => ?_⟩
    refine (mul_le_mul_of_nonneg_left (Classical.sum_derivative hG.smooth hs hc (x,v) m)
      (pow_nonneg (bracket_pos v).le k)).trans ?_
    rw [mul_add,mul_left_comm _ c]
    exact add_le_add (hD x v hx) (mul_le_mul_of_nonneg_left (hE x v hx) hc)

/-- The initial conditions of Theorem 1 are preserved under the addition
of the full Gaussian pulse or any finite segment with a nonnegative
coefficient. The threshold precedes the choice of background. -/
theorem initial_data (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (b : Bool) :
    ∀ᶠ N in atTop, ∀ {G : Gas}, Initial G → ∀ c ≥ (0:ℝ), ∀ {F : Gas},
      (∀ x v, F 0 x v = G 0 x v + c * series ε T S (exponent b) N 0 x v) →
      Initial F ∧ ∀ j, Initial (G + c • segment ε T S (exponent b) N j) := by
  filter_upwards [initial_bounds hS hε hT b,eventually_nonnegative hS hε T (exponent_upper b)]
    with N hn hp G hG c hc F hi
  refine ⟨combine_initial hG hc hi (hp.1 0) hn.smooth hn.bounded_three hn.local_rapid,
    fun j => ?_⟩
  have h := hn.rapid j
  refine combine_initial (H := segment ε T S (exponent b) N j)
    hG hc (fun _ _ => rfl) (hp.2 j 0) h.smooth ?_ ?_
  · intro m _
    simpa only [pow_zero,one_mul] using h.bound m 0
  · intro m k _
    obtain ⟨C,_,hC⟩ := h.bound m k
    exact ⟨C,fun x v _ => hC (x,v)⟩

end BoltzmannBlowup.Fluid.GaussianPulse
