module

public import Landau.Linear.Regularity

/-!
# Passage of the directional Hessians through the Euler step

For the linear equation in §3.1 (`eq:delay`), both the points of
evaluation and the directions of the second derivatives vary.
`Controlled.near_second` takes care of both by using the convergence
on the second tangent lift. `Controlled.near_rhs` then bounds the
error in a difference quotient using the limiting right hand side at
one fixed space-time point.
-/

@[expose] public section

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ} {a b t : ℝ}

namespace Controlled

variable [FiniteDimensional ℝ E]

/-- Directional Hessians converge even for varying points and directions. -/
theorem near_second (c : Controlled a b V F) (ht : t ∈ Icc a b) (x v : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in mesh, ∀ n : ℕ, node a r n ≤ b →
      |node a r n - t| ≤ δ → ∀ y w, ‖y - x‖ ≤ δ → ‖w - v‖ ≤ δ →
      |second (euler V F a r n) y w - second (evolution V F a t) x v| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := c.lift.lift.near_limit ht ((x, v), (v, 0)) hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with r hr n hn hnt y w hy hw
  have hd : ‖((y, w), (w, (0 : E))) - ((x, v), (v, 0))‖ ≤ δ := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_le_iff]
    exact ⟨⟨hy, hw⟩, hw, hδ.le⟩
  have hh := hr n hn hnt _ hd
  rw [← c.lift.euler_lift r n hn, ← c.euler_lift r n hn, ← c.lift.evolution_lift ht,
    ← c.evolution_lift ht] at hh
  rw [← liftSource_twice (fun _ => euler V F a r n) 0 (c.euler_smooth r n hn),
    ← liftSource_twice (evolution V F a) t (c.evolution_contDiff ht)]
  exact hh

private theorem near_column (c : Controlled a b V F) (ht : t ∈ Icc a b) (x : E)
    (i : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ r in mesh, ∀ n : ℕ, node a r n ≤ b →
      |node a r n - t| ≤ η → ∀ s : ℝ, |s| ≤ r →
      |second (euler V F a r n) (x + s • V i (node a r n) x) (V i (node a r n) x) -
        second (evolution V F a t) x (V i t x)| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := c.near_second ht x (V i t x) hε
  have hv : ContinuousOn (fun s => V i s x) (Icc a b) :=
    (c.fields i).continuousOn.comp (f := fun s => (s, x)) (by fun_prop)
      (fun _ hs => ⟨hs, trivial⟩)
  obtain ⟨ρ, hρ, hV⟩ := Metric.continuousWithinAt_iff.mp (hv t ht) δ hδ
  have hD : 0 < δ + ‖V i t x‖ := by positivity
  refine ⟨min δ (ρ / 2), lt_min hδ (half_pos hρ), ?_⟩
  filter_upwards [h, mesh_zero.eventually_le_const (div_pos hδ hD)]
    with r hr hsize n hn hnt s hs
  have h₁ : ‖V i (node a r n) x - V i t x‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (hV (node_mem hn) (by rw [Real.dist_eq]; exact
      (hnt.trans (min_le_right _ _)).trans_lt (half_lt_self hρ))).le
  have h₂ := (norm_le_norm_sub_add (V i (node a r n) x) (V i t x)).trans
    (add_le_add_left h₁ _)
  refine hr _ hn (hnt.trans (min_le_left _ _)) _ _ ?_ h₁
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans
    ((le_div_iff₀ hD).mp (hs.trans hsize))

/-- Local residual estimate for all nodes near the time in question.
The comparison slope is frozen at the limiting solution. -/
theorem near_rhs (c : Controlled a b V F) (ht : t ∈ Icc a b) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in mesh, ∀ n : ℕ, node a r n ≤ b → |node a r n - t| ≤ δ →
      |euler V F a r (n + 1) x - euler V F a r n x -
        dt r * (diffusion (fun i => V i t x) (evolution V F a t) x + F t x)| ≤ ε * dt r := by
  have hε' : 0 < ε / 7 := by positivity
  have hf : ContinuousOn (fun s => F s x) (Icc a b) :=
    c.source.continuousOn.comp (f := fun s => (s, x)) (by fun_prop)
      (fun _ hs => ⟨hs, trivial⟩)
  obtain ⟨ρ, hρ, hF⟩ := Metric.continuousWithinAt_iff.mp (hf t ht) _ hε'
  choose η hη he using fun i => c.near_column ht x i hε'
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ η Finset.univ_nonempty
  refine ⟨min (ρ / 2) (η j), lt_min (half_pos hρ) (hη _), ?_⟩
  filter_upwards [mesh_small, eventually_all.mpr he] with r hr h n hn hnt
  have h₁ : |F (node a r n) x - F t x| ≤ ε / 7 := by
    rw [← Real.dist_eq]
    exact (hF (node_mem hn) (by rw [Real.dist_eq]; exact
      (hnt.trans (min_le_left _ _)).trans_lt (half_lt_self hρ))).le
  have h₂ (i : Fin 3) := h i n hn ((hnt.trans (min_le_right _ _)).trans
    (hj i (Finset.mem_univ _)))
  have h₃ := update_error (V := V) (A := fun i => second (evolution V F a t) x (V i t x))
    (c.euler_smooth _ _ hn) x hr.1.le hε'.le h₁ h₂
  rw [show 7 * (ε / 7) = ε by ring] at h₃
  simpa only [euler, diffusion, second_eq_iterated] using h₃

end Controlled
end Landau.Linear
