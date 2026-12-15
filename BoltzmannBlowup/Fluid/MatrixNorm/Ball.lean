module

public import BoltzmannBlowup.Fluid.MatrixNorm.Local

/-!
# The Sobolev space H¹ on a ball

For Theorem 1 (iv), `th:main`, realise H¹ as the closed subspace
`ballGraph` of the Hilbert sum of four vector-valued L² spaces.
Only test functions compactly supported inside the open ball impose
constraints, so there is no boundary condition. The theorem
`norm_ofWeakOn` computes the actual norm of each restricted field
and its weak derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.MatrixNorm

open Rough CompactProfile
open Velocity (ballMeasure)

/-- Vector-valued L² on the ball of radius R. -/
abbrev BallField (R : ℝ) := Lp Vel 2 (ballMeasure R)

/-- Hilbert sum of the three L² gradient columns on the ball. -/
abbrev BallColumns (R : ℝ) := PiLp 2 (fun _ : Idx => BallField R)

/-- Hilbert sum of the field and its three gradient columns. -/
abbrev BallAmbient (R : ℝ) := WithLp 2 (BallField R × BallColumns R)

/-- Smooth scalar tests compactly supported in the open ball. -/
abbrev BallProbe (R : ℝ) :=
  {φ : Probe // tsupport φ.val ⊆ Metric.ball (0:Vel) R}

/-- Testing an L² vector field on the ball against a continuous scalar. -/
def ballTest (R : ℝ) {φ : Vel → ℝ} (hφ : Continuous φ) : BallField R →L[ℝ] Vel :=
  (times.lpPairing (ballMeasure R) 2 2).flip ((Velocity.local_mem hφ R 2).toLp φ)

/-- The weak derivative identity written as a continuous linear residual. -/
def ballResidual (R : ℝ) (i : Idx) (φ : BallProbe R) : BallAmbient R →L[ℝ] Vel :=
  (ballTest R φ.val.property.1.continuous).comp
    ((PiLp.proj 2 _ i).comp (WithLp.sndL 2 ℝ _ _)) +
  (ballTest R (partialTest_continuous i φ.val)).comp (WithLp.fstL 2 ℝ _ _)

/-- The graph of the weak derivative on the open ball. -/
def ballGraph (R : ℝ) : Submodule ℝ (BallAmbient R) :=
  ⨅ i : Idx, ⨅ φ : BallProbe R, LinearMap.ker (ballResidual R i φ).toLinearMap

/-- The derivative graph is closed, as each test gives a closed constraint. -/
theorem ballGraph_closed (R : ℝ) : IsClosed (ballGraph R : Set (BallAmbient R)) := by
  simp only [ballGraph,Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => (ballResidual R i φ).isClosed_ker

/-- H¹ of vector fields on the ball with its usual Hilbert norm. -/
abbrev H1 (R : ℝ) := ↥(ballGraph R)

/-- Completeness of H¹ on the ball. -/
instance completeH1 (R : ℝ) : CompleteSpace (H1 R) :=
  completeSpace_coe_iff_isComplete.mpr (ballGraph_closed R).isComplete

variable {A : Data} {R : ℝ}

private theorem ballTest_pair {φ : Vel → ℝ} (hφ : Continuous φ) {u : Vel → Vel}
    (hu : MemLp u 2 (ballMeasure R)) :
    ballTest R hφ (hu.toLp u) = ∫ x, φ x • u x ∂ballMeasure R := by
  change times.lpPairing (ballMeasure R) 2 2 (hu.toLp u)
    ((Velocity.local_mem hφ R 2).toLp φ) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp,(Velocity.local_mem hφ R 2).coeFn_toLp] with x hx hy
  rw [hx,hy]
  rfl

/-- The L² classes of the field and derivative columns on the ball. -/
def ballPair (A : Data) (ha : FiniteH1 (ballMeasure R) A) : BallAmbient R :=
  WithLp.toLp 2 (ha.value.toLp A.1,WithLp.toLp 2 fun i => (ha.column i).toLp (A.2 i))

/-- The local derivative identity on representatives is exactly membership
in the closed graph. -/
theorem mem_ballGraph (ha : FiniteH1 (ballMeasure R) A) :
    ballPair A ha ∈ ballGraph R ↔ ∀ i, ∀ φ : BallProbe R,
      (∫ x, φ.val.val x • A.2 i x ∂ballMeasure R) =
        -(∫ x, partialTest i φ.val x • A.1 x ∂ballMeasure R) := by
  have he (i : Idx) (φ : BallProbe R) :
      ballResidual R i φ (ballPair A ha) = (∫ x, φ.val.val x • A.2 i x ∂ballMeasure R) +
        ∫ x, partialTest i φ.val x • A.1 x ∂ballMeasure R := by
    change ballTest R φ.val.property.1.continuous ((ha.column i).toLp (A.2 i)) +
      ballTest R (partialTest_continuous i φ.val) (ha.value.toLp A.1) = _
    rw [ballTest_pair,ballTest_pair]
  simp only [ballGraph,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,he,
    eq_neg_iff_add_eq_zero]

/-- A global weak derivative restricts to the weak derivative on each
ball because each local test and its derivatives vanish outside. -/
theorem ballPair_mem (ha : FiniteH1 (ballMeasure R) A) (hw : Weak A) :
    ballPair A ha ∈ ballGraph R := by
  rw [mem_ballGraph]
  intro i φ
  have hs (x : Vel) (hx : x ∉ Metric.ball (0:Vel) R) : x ∉ tsupport φ.val.val :=
    fun hh => hx (φ.property hh)
  unfold ballMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (hs x hx),zero_smul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [partialTest,fderiv_of_notMem_tsupport ℝ (hs x hx)])]
  exact (hw i φ.val.val φ.val.property.1 φ.val.property.2).2.2

/-- Restriction of a weakly differentiable field to H¹ on the ball. -/
def ofWeakOn (A : Data) (ha : FiniteH1 (ballMeasure R) A) (hw : Weak A) : H1 R :=
  ⟨ballPair A ha,ballPair_mem ha hw⟩

/-- The norm on the local derivative graph is the ordinary H¹ norm. -/
theorem norm_ofWeakOn (ha : FiniteH1 (ballMeasure R) A) (hw : Weak A) :
    ‖ofWeakOn A ha hw‖ = h1Norm (ballMeasure R) A := by
  change ‖ballPair A ha‖ = _
  rw [WithLp.prod_norm_eq_of_L2,PiLp.norm_sq_eq_of_L2,ha.h1Norm_eq]
  change Real.sqrt (‖ha.value.toLp A.1‖ ^ 2 + ∑ i, ‖(ha.column i).toLp (A.2 i)‖ ^ 2) = _
  simp only [Lp.norm_toLp]

end BoltzmannBlowup.Fluid.MatrixNorm
