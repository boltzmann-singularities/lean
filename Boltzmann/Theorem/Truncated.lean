module

public import Boltzmann.Theorem.Profiles
public import Boltzmann.Fast.Blowup
public import Boltzmann.Data.SchwartzCorollary

/-!
# Approximation by smooth rapidly decreasing solutions

The constants in the final corollary of §6 are uniform in both the
amplitude ε and velocity radius R. We obtain a whole family, to which
`SchwartzApproximation.sequence` applies directly.

Section 6 (`sec:consequences`). See `AllOrders.schwartz` and `Cutoff.schwartz`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Filter ProfileIndex
open scoped ContDiff Topology

variable {p γ s : ℝ} {N : Bool} {L : AngularLaw s N}

namespace ProfileIndex

/-- Evaluation of the truncated family, extended by zero outside its
parameter set so it can be used in limit statements as R tends to infinity. -/
def evaluate {r : ℝ} (f : ProfileIndex r → Gas) (R ε : ℝ) : Gas :=
  if h : 2 ≤ R ∧ ε ∈ Ioc (0 : ℝ) r then f (⟨ε,h.2⟩, some ⟨R,h.1⟩) else 0

/-- Evaluation for a valid pair of parameters. -/
theorem evaluate_eq {r R ε : ℝ} (f : ProfileIndex r → Gas) (hR : 2 ≤ R)
    (hε : ε ∈ Ioc (0 : ℝ) r) :
    evaluate f R ε = f (⟨ε,hε⟩, some ⟨R,hR⟩) := dite_eq_left ⟨hR,hε⟩

end ProfileIndex

/-- The Schwartz corollary of §6 from the uniform estimates in §4. -/
theorem AllOrders.schwartz (hu : AllOrders p γ s L) (hp : Parameters p γ s N) :
    SchwartzApproximation p γ s L := by
  obtain ⟨r, hr, F, φ, f, h⟩ := hu.profiles hp
  obtain ⟨hreg, A, _, ha⟩ := h.regularity
  obtain ⟨b, c, C, hb, hc, hC, hblow⟩ := Fast.blowup_truncated hp L A
  have he := fun {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (min r b)) =>
    (show ε ∈ Ioc (0 : ℝ) r from ⟨hε.1, hε.2.trans (min_le_left _ _)⟩)
  refine ⟨min r b, c, C, evaluate f, lt_min hr hb, hc, hC, ?_, ?_, ?_⟩
  · intro R hR ε hε
    let a : ProfileIndex r := (⟨ε,he hε⟩, some ⟨R,hR⟩)
    rw [evaluate_eq f hR (he hε)]
    obtain ⟨hv, hw, _⟩ := h.limit.rapid_truncated hp L h.pos h.le_one Nat.succ_pos
      h.uniform h.equations a (by linarith : 0 < R) (fun _ _ => le_rfl)
    exact ⟨h.solves a, Fast.smooth_slab hp L (h.limit.regular a) (h.solves a) hv, hw⟩
  · intro z hz
    obtain ⟨B, hB, hS⟩ := h.limit.sobolev hp.p_gt h.pos z hz
    refine ⟨B, hB, ?_⟩
    intro R hR ε hε
    rw [evaluate_eq f hR (he hε)]
    exact hS (⟨ε,he hε⟩, some ⟨R,hR⟩)
  · have ht : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝[>] 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop (2 : ℝ), ht.eventually hblow] with R hR hB
    intro ε hε
    let a : ProfileIndex r := (⟨ε,he hε⟩, some ⟨R,hR⟩)
    rw [evaluate_eq f hR (he hε)]
    have hq := hB hε.1 (hε.2.trans (min_le_right _ _)) (f := f a)
    rw [one_div_one_div] at hq
    exact hq (h.solves a) (hreg a) (ha a)

/-- The Schwartz corollary for all cutoff kernels in the paper. -/
theorem Cutoff.schwartz (hp : Parameters p γ s false) (A : AngularLaw s false) :
    SchwartzApproximation p γ s A :=
  (Cutoff.allOrders hp A).schwartz hp

end Boltzmann
