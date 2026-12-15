module

public import BoltzmannBlowup.Fluid.Classical.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Passing a uniform quadratic Taylor estimate to the limit

In §5 (`eq:control`) we use local compactness of the derivative values,
which are finite-dimensional, and the uniform bound on the next derivative.
The quadratic Taylor estimate identifies every cluster value uniquely.
The same argument gives joint continuity in the time parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A quadratic first-order Taylor estimate on the unit ball. -/
def Quadratic (f : E → F) (D : E →L[ℝ] F) (x : E) (B : ℝ) : Prop :=
  ∀ h : E, ‖h‖ ≤ 1 → ‖f (x+h) - f x - D h‖ ≤ B * ‖h‖ * ‖h‖

namespace Quadratic

variable {f : E → F} {D : E →L[ℝ] F} {x : E} {A B : ℝ}

/-- The Taylor inequality gives the exact Fréchet derivative. -/
theorem hasFDerivAt (h : Quadratic f D x B) : HasFDerivAt f D x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun z : E => B * ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using (continuous_norm.tendsto (0 : E)).const_mul B
  filter_upwards [ht.eventually (gt_mem_nhds hc),
    Metric.closedBall_mem_nhds (0 : E) one_pos] with z hz hz'
  rw [Metric.mem_closedBall,dist_zero_right] at hz'
  exact (h z hz').trans (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))

/-- Produce the Taylor estimate from a bound for the next derivative. -/
theorem of_second {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G}
    (hf : Differentiable ℝ f) (hd : Differentiable ℝ g)
    {e : G ≃ₗᵢ[ℝ] (E →L[ℝ] F)} (he : fderiv ℝ f = e ∘ g)
    (hB : 0 ≤ B) (hb : ∀ y ∈ Metric.closedBall x 1, ‖fderiv ℝ g y‖ ≤ B) :
    Quadratic f (fderiv ℝ f x) x B := by
  intro z hz
  have hx := Metric.mem_closedBall_self (x := x) (norm_nonneg z)
  have hy : x + z ∈ Metric.closedBall x ‖z‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hc := convex_closedBall x ‖z‖
  have hsub := Metric.closedBall_subset_closedBall (x := x) hz
  have he (y : E) (hy : y ∈ Metric.closedBall x ‖z‖) :
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * ‖z‖ := by
    rw [he, Function.comp_apply, Function.comp_apply, ← map_sub, e.norm_map]
    refine (hc.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) (fun y hym => hb y (hsub hym)) hx hy).trans ?_
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    exact mul_le_mul_of_nonneg_left hy hB
  simpa only [add_sub_cancel_left] using
    hc.norm_image_sub_le_of_norm_fderiv_le' (fun y _ => hf y) he hx hy

variable {I : Type} {l : Filter I} [l.NeBot] {g : I → E → F} {z : I → E}
  {d : I → E →L[ℝ] F}

omit [l.NeBot] in
/-- Passing the estimate through an arbitrary cluster limit. -/
theorem of_cluster (hg : ∀ h, Tendsto (fun i => g i (z i + h)) l (𝓝 (f (x+h))))
    (hq : ∀ᶠ i in l, Quadratic (g i) (d i) (z i) B) (hD : MapClusterPt D l d) :
    Quadratic f D x B := by
  let L := comap d (𝓝 D) ⊓ l
  have : L.NeBot := neBot_inf_comap_iff_map'.mpr hD
  have hd : Tendsto d L (𝓝 D) := tendsto_comap.mono_left inf_le_left
  have hle : L ≤ l := inf_le_right
  have h0 : Tendsto (fun i => g i (z i)) L (𝓝 (f x)) := by
    simpa only [add_zero] using (hg 0).mono_left hle
  intro v hv
  have ha : Tendsto (fun i => d i v) L (𝓝 (D v)) :=
    ((continuous_id.clm_apply continuous_const).tendsto D).comp hd
  exact le_of_tendsto ((((hg v).mono_left hle).sub h0).sub ha).norm
    ((hq.filter_mono hle).mono fun _ hi => hi v hv)

/-- In finite dimensions, bounded derivatives plus a uniform Taylor
estimate yield convergence of the derivatives whenever the functions
converge pointwise on translates of the centres. -/
theorem limit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hg : ∀ h, Tendsto (fun i => g i (z i + h)) l (𝓝 (f (x+h))))
    (hb : ∀ᶠ i in l, ‖d i‖ ≤ A)
    (hq : ∀ᶠ i in l, Quadratic (g i) (d i) (z i) B) :
    DifferentiableAt ℝ f x ∧ Tendsto d l (𝓝 (fderiv ℝ f x)) ∧
      Quadratic f (fderiv ℝ f x) x B := by
  have hmem : ∀ᶠ i in l, d i ∈ Metric.closedBall 0 A :=
    hb.mono fun _ h => by rwa [Metric.mem_closedBall,dist_zero_right]
  have hcompact := isCompact_closedBall (0 : E →L[ℝ] F) A
  have ht : Tendsto d l (𝓝 (fderiv ℝ f x)) :=
    hcompact.tendsto_nhds_of_unique_mapClusterPt hmem fun D _ h =>
      (of_cluster hg hq h).hasFDerivAt.fderiv.symm
  have hh := of_cluster hg hq ht.mapClusterPt
  exact ⟨hh.hasFDerivAt.differentiableAt, ht, hh⟩

end Quadratic

/-- Iterated Fréchet derivatives over finite-dimensional spaces take values
in finite-dimensional spaces. -/
theorem finite_jet [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (m : ℕ) :
    FiniteDimensional ℝ (E [×m]→L[ℝ] F) := by
  induction m with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ n ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm.toLinearEquiv.finiteDimensional

end BoltzmannBlowup.Fluid.Classical
