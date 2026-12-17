module

public import Landau.Linear.Smooth
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Slab calculus for the coefficients

In §3.1 (`eq:delay`), factorisation of a positive diffusion matrix
uses products, reciprocals and square roots. The spatial calculus works
under joint continuity of the spatial derivatives. In particular the
time dependence may have corners at the delay times. The proof of
`SpatiallySmooth.comp_at` uses the higher chain rule on the spatial slices.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Linear.SpatiallySmooth

variable {a b : ℝ}
variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Postcomposition by a map smooth at the values attained by the family. -/
theorem comp_at {f : ℝ → E → X} {g : X → Y} (hf : SpatiallySmooth a b f)
    (hg : ∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ ∞ g (f t x)) :
    SpatiallySmooth a b (fun t x => g (f t x)) := by
  refine ⟨fun t ht => contDiff_iff_contDiffAt.mpr fun x =>
    (hg _ ht _).comp x (hf.smooth t ht).contDiffAt, fun k => ?_⟩
  let S := Icc a b ×ˢ (univ : Set E)
  have h₁ (j : ℕ) : ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ j g (f p.1 p.2)) S :=
    fun p hp => ((hg _ hp.1 p.2).continuousAt_iteratedFDeriv (k := j)
      (by simp)).comp_continuousWithinAt (f := fun q : ℝ × E => f q.1 q.2)
        (hf.continuousOn p hp)
  have hh : ContinuousOn (fun p : ℝ × E => (ftaylorSeries ℝ g (f p.1 p.2)).taylorComp
      (ftaylorSeries ℝ (f p.1) p.2) k) S := by
    unfold FormalMultilinearSeries.taylorComp
    apply continuousOn_finsetSum
    intro c _
    let A := c.compAlongOrderedFinpartitionL ℝ E X Y
    have hi : ContinuousOn (fun p : ℝ × E => fun i =>
        iteratedFDeriv ℝ (c.partSize i) (f p.1) p.2) S :=
      continuousOn_pi.mpr fun i => hf.joint _
    exact A.continuous_uncurry_of_multilinear.comp_continuousOn
      ((h₁ c.length).prodMk hi)
  exact hh.congr fun p hp => iteratedFDeriv_comp (hg _ hp.1 _) (hf.smooth _ hp.1).contDiffAt
    (by simp)

/-- A spatially constant family is smooth when its value varies continuously. -/
theorem spatial_const {f : ℝ → X} (hf : ContinuousOn f (Icc a b)) :
    SpatiallySmooth a b (fun t (_ : E) => f t) := by
  refine ⟨fun _ _ => contDiff_const, fun k => ?_⟩
  cases k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E X).symm.continuous.comp_continuousOn
      (hf.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  | succ k =>
    simp only [iteratedFDeriv_succ_const]
    exact continuousOn_const

/-- A constant vector or scalar on the slab. -/
theorem const (x : X) : SpatiallySmooth a b (fun _ (_ : E) => x) :=
  of_contDiff contDiff_const

/-- Scalar multiplication by a spatially smooth family. -/
theorem smul {f : ℝ → E → ℝ} {g : ℝ → E → X} (hf : SpatiallySmooth a b f)
    (hg : SpatiallySmooth a b g) : SpatiallySmooth a b (fun t x => f t x • g t x) :=
  hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

/-- Products of scalar coefficients. -/
theorem mul {f g : ℝ → E → ℝ} (hf : SpatiallySmooth a b f) (hg : SpatiallySmooth a b g) :
    SpatiallySmooth a b (fun t x => f t x * g t x) :=
  hf.bilinear hg (ContinuousLinearMap.mul ℝ ℝ)

/-- Negative of a spatially smooth function. -/
theorem neg {f : ℝ → E → X} (hf : SpatiallySmooth a b f) :
    SpatiallySmooth a b (fun t x => -f t x) :=
  hf.comp_at (g := fun x => -x) (fun _ _ _ => contDiffAt_id.neg)

/-- Differences of vector coefficients. -/
theorem sub {f g : ℝ → E → X} (hf : SpatiallySmooth a b f) (hg : SpatiallySmooth a b g) :
    SpatiallySmooth a b (fun t x => f t x - g t x) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Natural powers of a real coefficient. -/
theorem pow {f : ℝ → E → ℝ} (hf : SpatiallySmooth a b f) (k : ℕ) :
    SpatiallySmooth a b (fun t x => f t x ^ k) :=
  hf.comp_at (g := fun x => x ^ k) (fun _ _ _ => contDiffAt_id.pow _)

/-- Reciprocals on a slab where the denominator is never zero. -/
theorem inv {f : ℝ → E → ℝ} (hf : SpatiallySmooth a b f)
    (hn : ∀ t ∈ Icc a b, ∀ x, f t x ≠ 0) :
    SpatiallySmooth a b (fun t x => (f t x)⁻¹) :=
  hf.comp_at (g := fun x => x⁻¹) (fun t ht x => contDiffAt_id.inv (hn t ht x))

/-- Division by a nowhere vanishing scalar coefficient. -/
theorem div {f g : ℝ → E → ℝ} (hf : SpatiallySmooth a b f) (hg : SpatiallySmooth a b g)
    (hn : ∀ t ∈ Icc a b, ∀ x, g t x ≠ 0) :
    SpatiallySmooth a b (fun t x => f t x / g t x) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

/-- The square root of a strictly positive scalar coefficient. -/
theorem sqrt {f : ℝ → E → ℝ} (hf : SpatiallySmooth a b f)
    (hp : ∀ t ∈ Icc a b, ∀ x, 0 < f t x) :
    SpatiallySmooth a b (fun t x => Real.sqrt (f t x)) :=
  hf.comp_at (g := Real.sqrt) (fun t ht x => Real.contDiffAt_sqrt (hp t ht x).ne')

/-- Finite sums preserve spatial smoothness with all derivative continuities. -/
theorem sum {ι : Type} {f : ι → ℝ → E → X} (s : Finset ι)
    (hf : ∀ i ∈ s, SpatiallySmooth a b (f i)) :
    SpatiallySmooth a b (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const _
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

end Landau.Linear.SpatiallySmooth
