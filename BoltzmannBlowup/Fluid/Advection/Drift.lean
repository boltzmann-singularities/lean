module

public import BoltzmannBlowup.Fluid.Advection.Order
public import BoltzmannBlowup.Fluid.Advection.Duhamel
public import BoltzmannBlowup.Fluid.Advection.Gaussian

/-!
# Divergence form of the temperature source

For the prescribed incompressible velocity in §2 (`sec:regular`),
`source_value` identifies the drift with a negative divergence.
`source_bound` places its outer derivative on the Gaussian, so that
the spatial estimates for the Picard iteration lose no derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

/-- Transport moved to the right side of the heat equation. -/
def source (U : Field) (f : Scalar) : Scalar :=
  (-1 : ℝ) • ∑ i : Idx, jet [i] (component U i * f)

variable {S t s : ℝ} {U : Field} {p f : Scalar}

/-- The drift is spatially regular and square integrable. Only the velocity
needs a spatial L² bound in the product. -/
theorem source_regular (hu : HydroSolution S U p) (hf : Bounded S f) :
    HydroRegular S (source U f) :=
  regular_scale (regular_sum fun i => regular_word
    (regular_mul (hu.velocity i).toHydroRegular hf) [i]) (-1)

/-- Incompressibility reduces the source to the ordinary transport term. -/
theorem source_value (hu : HydroSolution S U p) (hf : Bounded S f) (ht : t ∈ Icc 0 S)
    (x : Vel) : source U f t x = -(∑ i, U t x i * D i (f t) x) := by
  have he (i : Idx) :
      jet [i] (component U i * f) t x =
        xDeriv [i] (component U i t) x * f t x + U t x i * D i (f t) x :=
    congrFun (Pressure.D_mul ((hu.velocity i).smooth _ ht) (hf.smooth () _ ht) i) x
  simp only [source,Pi.smul_apply,Finset.sum_apply,he,smul_eq_mul,neg_one_mul,
    Finset.sum_add_distrib,← Finset.sum_mul,hu.div _ ht x,zero_mul,zero_add]

private theorem source_word (hu : HydroSolution S U p) (hf : Bounded S f)
    (hs : s ∈ Icc 0 S) (l : List Idx) :
    xDeriv l (source U f s) =
      fun x => - ∑ i, D i (xDeriv l (component U i s * f s)) x := by
  have hd (i : Idx) : ContDiff ℝ ∞ (component U i s * f s) :=
    ((hu.velocity i).smooth _ hs).mul (hf.smooth () _ hs)
  let G := fun i => D i (component U i s * f s)
  have hg (i : Idx) : ContDiff ℝ ∞ (G i) := Pressure.smooth_D (hd i) i
  have he : source U f s = fun x => (-1 : ℝ) * (∑ i, G i) x := by
    simp only [source,Pi.smul_apply,Finset.sum_apply]
    rfl
  rw [he,Expansion.coordinate_scale (Pressure.smooth_sum hg),sum_word hg]
  funext x
  rw [neg_one_mul,Finset.sum_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => congrFun (coord_word (hd i) i l) x)

private theorem heat_negative_divergence {G : Idx → Vel → ℝ}
    (hg : ∀ i, Slice (G i)) (t : ℝ) (x : Vel) :
    heat t (fun z => -(∑ i, D i (G i) z)) x = -(∑ i, heat t (D i (G i)) x) := by
  unfold heat mean
  simp only [neg_mul,Finset.sum_mul,integral_neg]
  rw [integral_finsetSum _ (fun i _ => heat_integrable ((hg i).coord i) t x)]

/-- The spatially differentiated heat average of the source costs only
one inverse standard deviation, at any finite derivative order. -/
theorem source_bound (hu : HydroSolution S U p) (hf : Bounded S f)
    (hs : s ∈ Icc 0 S) (ht : 0 < t) {k : ℕ} {A B : ℝ}
    (ha : ∀ i, Order k (component U i s) A) (hb : Order k (f s) B)
    (l : List Idx) (hl : l.length ≤ k) (x : Vel) :
    |heat t (xDeriv l (source U f s)) x| ≤
      (spread t)⁻¹ * (3 * 2 ^ k * A * firstMoment) * B := by
  have hg (i : Idx) : Slice (xDeriv l (component U i s * f s)) :=
    (regular_slice (regular_mul (hu.velocity i).toHydroRegular hf) hs).word l
  have hc (i : Idx) : ∀ z, |xDeriv l (component U i s * f s) z| ≤ 2 ^ k * A * B :=
    Order.product ((hu.velocity i).smooth _ hs) (hf.smooth () _ hs) (ha i) hb l hl
  rw [source_word hu hf hs,heat_negative_divergence hg,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => heat_gradient (hg i) (hc i) ht x i)).trans_eq ?_)
  rw [Fin.sum_univ_three]
  ring

end BoltzmannBlowup.Fluid.Thermal.Advection
