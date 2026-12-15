module

public import BoltzmannBlowup.Fluid.CompactProfile.Graph
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The velocity determines the weak derivative

For `eq:profile`, a path in X may be prescribed using just its velocity
in L⁶. We recover the three columns by uniqueness of distributional
derivatives. Almost everywhere equal representatives give the same
point and exactly the same distance in X.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

/-- Projection from the weak derivative graph to L⁶. -/
def value : X →L[ℝ] Lp Vel 6 (volume : Measure Vel) :=
  (WithLp.fstL 1 ℝ _ _).comp graph.subtypeL

/-- A choice of representatives for a point of X. -/
def samples (z : X) : Data := (z.val.fst,fun i => z.val.snd i)

/-- The representatives have all required integrability properties. -/
theorem samples_finite (z : X) : FiniteX (samples z) :=
  ⟨Lp.memLp _,fun _ => Lp.memLp _⟩

/-- Passing back to Lᵖ classes recovers the point of the graph. -/
theorem pair_samples (z : X) : pair (samples z) (samples_finite z) = z.val := by
  apply WithLp.ofLp_injective 1
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · exact Lp.toLp_coeFn z.val.fst (Lp.memLp _)
  · exact Lp.toLp_coeFn (z.val.snd i) (Lp.memLp _)

/-- Every point of the closed graph has genuine weak gradients. -/
theorem samples_weak (z : X) : Weak (samples z) := by
  rw [← mem_graph _ (samples_finite z),pair_samples]
  exact z.property

/-- The projection to the L⁶ field is injective. -/
theorem value_injective : Function.Injective value := by
  intro z w he
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  refine Prod.ext he (PiLp.ext fun i => Lp.ext ?_)
  have hu : (samples z).1 = (samples w).1 := by
    change z.val.fst = w.val.fst at he
    unfold samples
    rw [he]
  apply ae_eq_of_integral_contDiff_smul_eq
    (((samples_finite z).column i).locallyIntegrable (by norm_num))
    (((samples_finite w).column i).locallyIntegrable (by norm_num))
  intro φ hφ hc
  rw [(samples_weak z i φ hφ hc).2.2,(samples_weak w i φ hφ hc).2.2,hu]

variable {A B : Data} {z w : X}

/-- Projection recovers the original velocity almost everywhere. -/
theorem value_ofWeak (A : Data) (ha : FiniteX A) (hw : Weak A) :
    value (ofWeak A ha hw) =ᵐ[volume] A.1 := ha.value.coeFn_toLp

/-- A point of X is determined by any representative of its velocity. -/
theorem eq_of_velocity (ha : FiniteX A) (hw : Weak A) (hz : value z =ᵐ[volume] A.1) :
    z = ofWeak A ha hw :=
  value_injective (Lp.ext (hz.trans (value_ofWeak A ha hw).symm))

/-- Norm computed from a weakly differentiable representative of the velocity. -/
theorem norm_of_velocity (ha : FiniteX A) (hw : Weak A) (hz : value z =ᵐ[volume] A.1) :
    ‖z‖ = size A := by
  rw [eq_of_velocity ha hw hz]
  exact pair_norm A ha

/-- Distance computed from weakly differentiable representatives of the velocities. -/
theorem dist_of_velocity (ha : FiniteX A) (ha' : Weak A) (hb : FiniteX B) (hb' : Weak B)
    (hz : value z =ᵐ[volume] A.1) (hw : value w =ᵐ[volume] B.1) :
    dist z w = size (A - B) := by
  rw [eq_of_velocity ha ha' hz,eq_of_velocity hb hb' hw]
  exact pair_dist A B ha hb

end BoltzmannBlowup.Fluid.CompactProfile
