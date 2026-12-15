module

public import BoltzmannBlowup.Fluid.VelocityTail.Initial
public import BoltzmannBlowup.Fluid.VelocityTail.Transverse
public import BoltzmannBlowup.Fluid.Conclusion.Diagonal

/-!
# Sharp algebraic decay on the common diagonal

The remark on algebraic velocity decay in §1, Theorem 1 (`th:main`), follows from
the lower bound after (3.6) and the initial formula (5.1). The family
in `exists_diagonal_tail` also satisfies all the fixed-scale assertions
of the theorem. The same choice of Knudsen numbers admits the smooth
comparison across the focus.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.Fluid

open Parabolic VelocityTail

variable {ε : ℕ → ℝ} {T : ℝ} {u w : Field}

/-- At a fixed stage and for either branch, one can choose a singular
solution with the sharp velocity tail using the prescribed heat seed. -/
theorem Stage.singular_tail {e : ℝ} {ψ : Vel → ℝ} {n : ℕ} {G : ℝ → Gas}
    (h : Stage e T u w ψ n G) (he : 0 < e) (hT : 0 < T) (b : Bool) :
    ∃ F, Focused e T (U T n) (S T n) (accuracy n) (rescaled u n) w b F ∧
      SingularData e T b F := by
  obtain ⟨F,hf,a,ha,_,_,H,hin,_,hi⟩ := h.singular b
  obtain ⟨_,_,hθ,_,_,_,_,hp⟩ := h.preparation
  refine ⟨F,hf,initial he hT (hT.trans (U_gt hT n)).le h.background ha hin ?_⟩
  intro x v
  rw [hi,hp.initial_eq a ha,hθ]

/-- Every member of the diagonal admits both singular branches with
the quantitative algebraic bounds at time zero. -/
theorem Diagonal.singular_tail (hd : Diagonal ε T u w) (hT : 0 < T) (b : Bool) (n : ℕ) :
    ∃ F, Focused (ε n) T (U T n) (S T n) (accuracy n) (rescaled u n) w b F ∧
      SingularData (ε n) T b F := by
  obtain ⟨_,_,h⟩ := hd.construction
  obtain ⟨_,hs⟩ := h n
  exact hs.singular_tail (hd.positive n) hT b

/-- A common sequence for both singular families with algebraic decay
and for the smooth comparison family, retaining the preparation limits. -/
theorem exists_diagonal_tail (hT : 0 < T) (hu : NS T u) (hw : Profile T w) :
    ∃ ε, Diagonal ε T u w ∧
      (∀ b : Bool, ∃ F : ℕ → Gas, PreparedFamily ε T u F ∧
        ∀ n, Focused (ε n) T (U T n) (S T n) (accuracy n) (rescaled u n) w b (F n) ∧
          SingularData (ε n) T b (F n)) ∧
      ∃ G : ℕ → Gas, PreparedFamily ε T u G ∧ ∀ n, SmoothThrough (ε n) T (G n) := by
  obtain ⟨e,hd⟩ := exists_diagonal hT hu hw
  refine ⟨e,hd,fun b => ?_,?_⟩
  · choose F hf ht using hd.singular_tail hT b
    exact ⟨F,prepared hT hu hd.limit (fun n => (hf n).toReady),fun n => ⟨hf n,ht n⟩⟩
  · choose G hg hs using hd.regular
    exact ⟨G,prepared hT hu hd.limit hg,hs⟩

end BoltzmannBlowup.Fluid
