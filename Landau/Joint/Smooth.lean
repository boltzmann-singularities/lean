module

public import Landau.Joint.Base
public import Landau.Joint.Differential

/-!
# Smoothness through the initial time

This completes the time differentiation at the end of §3
(`sec:construction`). Starting with all fixed spatial derivatives,
(2.1) (`eq:g`) gives each successive joint derivative with polynomial
loss on closed slabs. The shear back to physical variables then gives
the smoothness claimed in Theorem 1.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau

open Joint

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- Each step uses the prescribed derivative in time, and two more
ordinary space derivatives on the right-hand side. -/
theorem Controlled.spatial (hg : Controlled ε C g) (m : ℕ) :
    Spatial m initial g := by
  induction m with
  | zero => exact spatial_zero hg
  | succ m ih =>
    have hr := ih.rhs (fun t ht k => ⟨C k, hg.norm k t ht⟩) ε
    refine ⟨hg.smooth, fun I => ?_⟩
    exact regular_succ (u := fun t => mixed I 1 (g t)) (ih.word I).growth
      (fun z hz => hg.dt I 1 z.1 hz.1 z.2)
      (fun z hz => ((Bernstein.mixed_smooth I 1 (hg.smooth _ hz.1)).differentiable
        (by simp) z.2).hasFDerivAt) (hr.word I) (ih.deriv I)

/-- Joint smoothness, up to t = 0, for any word of ordinary spatial
derivatives. -/
theorem Controlled.word_contDiffOn (hg : Controlled ε C g) {r : ℕ} (I : Word r) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Phase => mixed I 1 (g z.1) z.2) (Ico 0 1 ×ˢ univ) :=
  contDiffOn_infty.mpr (fun m => ((hg.spatial m).word I).cont)

/-- On each closed pre-focusing slab every time and space derivative
of a fixed spatial word is bounded by P times a polynomial. -/
theorem Controlled.joint_bound (hg : Controlled ε C g) {r : ℕ} (I : Word r) (m : ℕ)
    {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) :
    ∃ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ q : Phase,
      ‖iteratedFDerivWithin ℝ m (fun z : ℝ × Phase => mixed I 1 (g z.1) z.2)
        (Ico 0 1 ×ˢ univ) (t, q)‖ ≤ A * (1 + ‖q‖) ^ k * P q.1 q.2 := by
  obtain ⟨k, A, hA, hb⟩ := ((hg.spatial m).word I).bound m le_rfl T hT
  exact ⟨k, A, hA, fun t ht q => hb (t, q) ht⟩

/-- The solution of the moving equation is jointly smooth in time and
phase space up to the initial time. -/
theorem Controlled.contDiffOn (hg : Controlled ε C g) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Phase => g z.1 z.2) (Ico 0 1 ×ˢ univ) :=
  hg.word_contDiffOn ![]

/-- The smoothness assertion in Theorem 1 in physical variables. -/
theorem Controlled.physical_contDiffOn (hg : Controlled ε C g) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Phase => physical ε g z.1 z.2.1 z.2.2)
      (Ico 0 1 ×ˢ univ) := by
  let S := fun z : ℝ × Phase => (z.1, z.2.1 + (1 - z.1) • z.2.2, z.2.2)
  have hs : ContDiff ℝ ∞ S := by unfold S; fun_prop
  exact contDiffOn_const.mul
    (hg.contDiffOn.comp hs.contDiffOn (fun _ hz => ⟨hz.1, mem_univ _⟩))

end Landau
