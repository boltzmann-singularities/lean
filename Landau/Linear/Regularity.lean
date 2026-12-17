module

public import Landau.Linear.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# All spatial orders for the linear equation

The smoothness assertion of §3.1 (`eq:delay`) follows by induction on
the number of tangent lifts. Finite dimensionality allows directional
continuity tests for the norm topology on multilinear maps. The result
`Controlled.evolution_smooth` includes joint continuity with the
time variable at every spatial order.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial derivatives of a directional derivative are the restrictions
of derivatives in the doubled space to horizontal directions. -/
theorem iterated_slope {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : E) {n : ℕ}
    (m : Fin (n + 1) → E) :
    iteratedFDeriv ℝ (n + 1) u x m =
      iteratedFDeriv ℝ n (slope u) (x, m (Fin.last n)) (fun i => (Fin.init m i, 0)) := by
  let v := m (Fin.last n)
  let P := ContinuousLinearMap.apply ℝ ℝ v
  let I := ContinuousLinearMap.inl ℝ E E
  let f (z : E × E) := slope u ((0, v) + z)
  have hd := hu.fderiv_right (m := ∞) (by simp)
  have hs : ContDiff ℝ ∞ (slope u) :=
    (hd.comp contDiff_fst).clm_apply contDiff_snd
  have hf : ContDiff ℝ ∞ f := hs.comp (contDiff_const.add contDiff_id)
  have he : P ∘ fderiv ℝ u = f ∘ I := by
    funext y
    change fderiv ℝ u y v = slope u ((0, v) + (y, 0))
    simp [slope]
  have h₁ := P.iteratedFDeriv_comp_left (hd.contDiffAt (x := x)) (i := n) (by simp)
  rw [he, I.iteratedFDeriv_comp_right hf x (by simp)] at h₁
  have h₂ := DFunLike.congr_fun h₁ (Fin.init m)
  rw [iteratedFDeriv_succ_apply_right]
  change iteratedFDeriv ℝ n (fun z => slope u ((0, v) + z)) (x, 0)
    (fun i => (Fin.init m i, 0)) = _ at h₂
  rw [iteratedFDeriv_comp_add_left, show (0, v) + (x, (0 : E)) = (x, v) by simp] at h₂
  exact h₂.symm

variable [FiniteDimensional ℝ E]

/-- Joint continuity of a family of multilinear maps can be tested on
all fixed tuples of vectors from a finite-dimensional domain. -/
theorem continuousOn_multilinear {X Y : Type} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set X} {n : ℕ}
    {f : X → E [×n]→L[ℝ] Y} (h : ∀ m, ContinuousOn (fun x => f x m) s) :
    ContinuousOn f s := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ E Y
    have ht : ContinuousOn (e ∘ f) s := h _
    exact (e.symm.continuous.comp_continuousOn ht).congr
      (fun x _ => (e.symm_apply_apply (f x)).symm)
  | succ n ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) Y
    have ht : ContinuousOn (e ∘ f) s := by
      apply continuousOn_clm_apply.mpr
      intro v
      exact ih fun m => h (Fin.cons v m)
    exact (e.symm.continuous.comp_continuousOn ht).congr
      (fun x _ => (e.symm_apply_apply (f x)).symm)

namespace Controlled

variable {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ} {a b t : ℝ}

/-- Spatial smoothness, by induction with an extra tangent variable
at each step. -/
theorem evolution_contDiff (c : Controlled a b V F) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (evolution V F a t) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (c.evolution_differentiable ht).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨c.evolution_differentiable ht, by simp, fun v => ?_⟩
    change ContDiff ℝ n (fun x => slope (evolution V F a t) (x, v))
    rw [c.evolution_lift ht]
    exact (ih c.lift).comp (contDiff_id.prodMk contDiff_const)

/-- Joint continuity of every spatial derivative, also at the two
time endpoints. -/
theorem evolution_joint (c : Controlled a b V F) (n : ℕ) :
    ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ n (evolution V F a p.1) p.2)
      (Icc a b ×ˢ univ) := by
  induction n generalizing E with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.comp_continuousOn
      c.evolution_continuousOn
  | succ n ih =>
    apply continuousOn_multilinear
    intro m
    let e (p : ℝ × E) := (p.1, (p.2, m (Fin.last n)))
    have h := (ih c.lift).comp (f := e) (s := Icc a b ×ˢ univ)
      (by unfold e; fun_prop) (fun _ hp => ⟨hp.1, trivial⟩)
    let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E × E) ℝ
      (fun i => (Fin.init m i, 0))
    apply (A.continuous.comp_continuousOn h).congr
    intro p hp
    exact (iterated_slope (c.evolution_contDiff hp.1) p.2 m).trans
      (by rw [c.evolution_lift hp.1]; rfl)

/-- Complete spatial regularity of the candidate for the linear equation. -/
theorem evolution_smooth (c : Controlled a b V F) :
    SpatiallySmooth a b (evolution V F a) :=
  ⟨fun _ ht => c.evolution_contDiff ht, c.evolution_joint⟩

end Controlled
end Landau.Linear
