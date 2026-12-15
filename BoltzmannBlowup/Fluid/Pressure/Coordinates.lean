module

public import BoltzmannBlowup.Fluid.Pressure.Primitive

/-!
# Coordinate calculus for the canonical pressure

We commute spatial derivatives of smooth fields and recover the
one-sided time derivatives of the coefficients in `eq:NS` from
integrated equations valid on the full closed slab used in `sec:regular`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open BoltzmannBlowup.Fluid.Regular

/-- A single partial derivative on a spatial slice. -/
def D (i : Idx) (g : Vel → ℝ) : Vel → ℝ := xDeriv [i] g

/-- The Laplacian on a spatial slice. -/
def lap (g : Vel → ℝ) : Vel → ℝ := ∑ i, D i (D i g)

section Spatial

variable {g h : Vel → ℝ} {G : Idx → Vel → ℝ}

/-- A derivative of a smooth function is smooth. -/
theorem smooth_D (hg : ContDiff ℝ ∞ g) (i : Idx) : ContDiff ℝ ∞ (D i g) :=
  smooth_xDeriv hg [i]

/-- Smoothness of an indexed sum. -/
theorem smooth_sum (hg : ∀ i, ContDiff ℝ ∞ (G i)) :
    ContDiff ℝ ∞ (∑ i, G i) := by
  rw [Fin.sum_univ_three]
  exact ((hg 0).add (hg 1)).add (hg 2)

/-- Coordinate differentiation distributes over finite sums. -/
theorem D_sum (hg : ∀ i, Differentiable ℝ (G i)) (a : Idx) :
    D a (∑ i, G i) = ∑ i, D a (G i) := by
  funext x
  change fderiv ℝ (∑ i, G i) x (axis a) = _
  rw [fderiv_sum (fun i _ => hg i x), sum_apply, Finset.sum_apply]
  rfl

/-- Coordinate derivative of a difference. -/
theorem D_sub (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (i : Idx) :
    D i (g - h) = D i g - D i h := by
  funext x
  change fderiv ℝ (g - h) x (axis i) = _
  rw [fderiv_sub (hg x) (hh x)]
  rfl

/-- Coordinate derivative of a scalar multiple. -/
theorem D_scale (hg : ContDiff ℝ ∞ g) (i : Idx) (c : ℝ) :
    D i (c • g) = c • D i g :=
  Expansion.coordinate_scale hg [i] c

/-- Coordinate derivative of a product. -/
theorem D_mul (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (i : Idx) :
    D i (g * h) = D i g * h + g * D i h :=
  Expansion.coordinate_product hg hh [] i

/-- Mixed partials of a smooth scalar function commute. -/
theorem D_comm (hg : ContDiff ℝ ∞ g) (i j : Idx) : D i (D j g) = D j (D i g) := by
  funext x
  have h : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs := (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  simp only [D, xDeriv]
  rw [fderiv_clm_apply h (differentiableAt_const (axis j)),
    fderiv_clm_apply h (differentiableAt_const (axis i))]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    (hasFDerivAt_const _ _).fderiv, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hs _ _

/-- Smoothness of the Laplacian. -/
theorem smooth_lap (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lap g) :=
  smooth_sum fun i => smooth_D (smooth_D hg i) i

/-- The Laplacian commutes with coordinate derivatives. -/
theorem D_lap (hg : ContDiff ℝ ∞ g) (i : Idx) : D i (lap g) = lap (D i g) := by
  unfold lap
  rw [D_sum (fun j => (smooth_D (smooth_D hg j) j).differentiable (by simp))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_comm (smooth_D hg j) i j, D_comm hg i j]

/-- Laplacian of the zero function. -/
theorem lap_zero : lap 0 = 0 := by
  funext x
  simp [lap, D, xDeriv]

/-- Laplacian of a finite sum. -/
theorem lap_sum (hg : ∀ i, ContDiff ℝ ∞ (G i)) : lap (∑ i, G i) = ∑ i, lap (G i) := by
  unfold lap
  rw [Finset.sum_comm (f := fun i j => D j (D j (G i)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_sum (fun i => (hg i).differentiable (by simp)),
    D_sum (fun i => (smooth_D (hg i) j).differentiable (by simp))]

/-- A derivative word distributes over subtraction. -/
theorem jet_sub (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (l : List Idx) :
    xDeriv l (g - h) = xDeriv l g - xDeriv l h := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change D i (xDeriv l (g - h)) = _
    rw [ih, D_sub ((smooth_xDeriv hg l).differentiable (by simp))
      ((smooth_xDeriv hh l).differentiable (by simp))]
    rfl

end Spatial

variable {S : ℝ} {f g : Scalar}

/-- All spatial derivatives satisfy the differentiated integrated equation. -/
theorem Evolves.spatial (h : Evolves S f g) (hf : SobolevSlab S f) (hg : SobolevSlab S g)
    (l : List Idx) : Evolves S (jet l f) (jet l g) := by
  intro t ht
  have hz : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [← primitive_jet hg ht, ← h t ht, jet_sub (hf.smooth t ht) (hf.smooth 0 hz)]
  rfl

/-- Identify the time derivative throughout the slab. -/
theorem Evolves.time_eq (h : Evolves S f g) (hg : SobolevSlab S g) (hS : 0 < S) :
    EqOn (hydroTime S f) g (Icc 0 S) := by
  intro t ht
  exact funext fun x => (h.deriv hg ht x).derivWithin (uniqueDiffOn_Icc hS t ht)

/-- A pair of Sobolev paths related by integration gives the regularity
required in the hydrodynamic expansion. -/
theorem Evolves.component (h : Evolves S f g) (hf : SobolevSlab S f) (hg : SobolevSlab S g)
    (hS : 0 < S) : HydroComponent S f := by
  have he := h.time_eq hg hS
  refine ⟨hf.regular, hg.regular.congr he, fun l t ht x => ?_⟩
  rw [he ht]
  exact (h.spatial hf hg l).deriv (hg.spatial l) ht x

end BoltzmannBlowup.Fluid.Pressure
