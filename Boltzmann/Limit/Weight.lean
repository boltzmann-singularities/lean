module

public import Boltzmann.Limit.Coefficient
public import Boltzmann.Geometry.Estimates

/-!
# The geometric weight meets the compactness requirements

The characteristic integrals are those of `lem:geometry` in §3. The
local majorant is explicit in the noncutoff case. For cutoff kernels
the inequality `k ≥ 1` always holds, so linear velocity growth suffices.

Lemma 2 (`lem:geometry`). See `transportWeight_collisionWeight`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Geometry MeasureTheory

/-- Both collision regimes meet the exact time-weight hypotheses used in §5. -/
theorem transportWeight_collisionWeight {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (A : AngularLaw s N) : TransportWeight (collisionWeight p γ s A) := by
  by_cases hN : N = true
  · subst N
    rw [collisionWeight_noncutoff]
    exact transportWeight_E hp.eta_nonneg hp.eta_lt_one
  have hk : 1 ≤ k p γ s := Nat.one_le_iff_ne_zero.mpr fun hk =>
    hN (hp.k_zero_forces_noncutoff hk).2.2
  have h := characteristicBounds_holds hp A
  refine ⟨fun t x v => zero_le_one.trans (h.1 t x v), h.2.1, ?_⟩
  intro R _
  obtain ⟨C, hC, hc⟩ := h.2.2.1 hk
  refine ⟨fun _ => C * (1 + R), integrableOn_const isCompact_Icc.measure_lt_top.ne, ?_⟩
  intro t ht _ x v hv
  apply (hc t (Ioo_subset_Icc_self ht) x v).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  have h' : bracket v ≤ 1 + ‖v‖ := by
    simpa [bracket] using Geometry.bracket_add (0 : Vel) v
  exact h'.trans (add_le_add_right hv _)

end Boltzmann
