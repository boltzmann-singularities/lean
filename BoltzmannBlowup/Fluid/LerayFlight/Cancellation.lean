module

public import BoltzmannBlowup.Fluid.LerayFlight.Pairing
public import BoltzmannBlowup.Fluid.LerayFlight.Scalar

/-!
# Orthogonality of a static pairing and its generator

For the fast acoustic system of Remark 4 (`sec:conclude`), the
integral in time of the product of an observation and its image
under the generator tends to zero. Only a single static test
is used at a time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {e : ℕ → ℝ} {p : ℕ → Scalar} {u : ℕ → Field} {U : ℝ}
  {φ : Potential} {W : Probe}

/-- Integral cancellation for the acoustic generator applied to a fixed pair. -/
theorem Acoustic.cancellation (h : Acoustic e p u) (hU : 0 < U)
    (hφ : Good φ) (hw : ∀ i, Good (W i)) :
    Tendsto (fun n => ∫ t in Icc 0 U,
      pairing (p n) (u n) t φ W *
        pairing (p n) (u n) t (divergence W) (drive φ)) atTop (𝓝 0) := by
  obtain ⟨d,E,C,hd,hdn,hen,hi,hc,hst⟩ := h.static U hU φ W hφ hw
  obtain ⟨D,hD⟩ := hd.bddAbove_range
  have hv := divergence_good hw
  obtain ⟨M,hM,hm⟩ := h.pairing_bound hφ hw
  obtain ⟨N,_,hn⟩ := h.pairing_bound hv hφ.drive
  let L := max M (max N (max D C))
  have h₁ : M ≤ L := le_max_left _ _
  have h₂ : N ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : D ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : C ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine scalar_cancellation (x := fun n t => pairing (p n) (u n) t φ W)
    (y := fun n t => pairing (p n) (u n) t (divergence W) (drive φ))
    (C := L) (w := E) hU.le h.small hd (fun n => ?_)
  exact ⟨h.positive n,hM.trans_le h₁,⟨hdn n,(hD (mem_range_self n)).trans h₃⟩,
    fun t ht => (hm n t ht.1).trans h₁,fun t ht => (hn n t ht.1).trans h₂,
    h.pairing_int hU.le hv hφ.drive n,h.pairing_product hU.le hφ hw hv hφ.drive n,
    hen n,hi n,(hc n).trans h₄,hst n⟩


end BoltzmannBlowup.Fluid.LerayFlight
