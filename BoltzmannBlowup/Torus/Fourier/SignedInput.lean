module

public import BoltzmannBlowup.Torus.Fourier.Free
public import BoltzmannBlowup.Torus.Fourier.SignedClass

/-!
# The signed iteration (§2.4, `eq:signed`)

The signed iterates (2.9) stay in a signed class and converge to the slab solution; this is
the input of the Fourier estimates of §4 on the iterates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The signed iteration (2.9) of §2.4. For small amplitude the signed
iterates stay in the signed ball of radius `2d` in the weight `W`, and they
converge on the slab to the slab solution (contraction in `sup |·|/W` as
for (2.7), by the gain bound (2.6); the slab solution is a fixed point of `signedMap d` by
`slabSol_mildLine`). The signed map is definitionally `signedSlabMap d`, so
this is `signedIter_ball` and `signedIter_tendsto`. -/
theorem signed_iteration : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε₂ →
    (∀ n, SignedClass (2 * d) (fSignedIter d n)) ∧
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      Tendsto (fun n => fSignedIter d n t x v) atTop (𝓝 (slabSol d t x v)) := by
  refine ⟨ε₁, ε₁_pos, le_rfl, fun d hd hds => ⟨fun n => ?_, fun t _ x v => ?_⟩⟩
  · have hb := signedIter_ball hd hds n
    exact ⟨hb.1, fourierSigned_fSignedIter_periodic d n, fun t _ x v => hb.2 t x v⟩
  · exact signedIter_tendsto hd hds t x v

end BoltzmannBlowup.Torus
