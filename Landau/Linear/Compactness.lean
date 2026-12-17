module

public import Landau.Linear.Consistency

/-!
# A common limit for all spatial orders

The compactness step in §3.1 (`eq:delay`) is implemented with an
ultrafilter refining positive radii tending to zero. This chooses the
same limiting process for every point and all tangent lifts. Compact
bounds give pointwise convergence. The estimates in space and grid
time upgrade it to the local control of `Controlled.near_limit`,
including when both the evaluation point and the grid node vary.
-/

@[expose] public section

noncomputable section
open Set Metric Filter Topology

namespace Landau.Linear

/-- A single converging mesh for the scheme and every lifted scheme. -/
def mesh : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ))

/-- The mesh uses arbitrarily small positive radii. -/
theorem mesh_le : (mesh : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _

/-- Along the chosen mesh the displacement tends to zero. -/
theorem mesh_zero : Tendsto (fun r : ℝ => r) mesh (𝓝 (0 : ℝ)) :=
  tendsto_id.mono_left (mesh_le.trans nhdsWithin_le_nhds)

/-- It suffices to use the growth estimates for positive radii at most one. -/
theorem mesh_small : ∀ᶠ r in mesh, r ∈ Ioc (0 : ℝ) 1 :=
  (Eventually.filter_mono mesh_le (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from
    self_mem_nhdsWithin)).and (mesh_zero.eventually_le_const zero_lt_one)

/-- Compactness along the chosen mesh. -/
theorem mesh_compact {Y : Type} [NormedAddCommGroup Y] [ProperSpace Y]
    {g : ℝ → Y} {B : ℝ} (h : ∀ᶠ r in mesh, ‖g r‖ ≤ B) :
    Tendsto g mesh (𝓝 (limUnder mesh g)) := by
  have hs : closedBall (0 : Y) B ∈ mesh.map g := by
    rw [Ultrafilter.mem_map]
    exact h.mono fun r hr => show g r ∈ closedBall (0 : Y) B by
      rwa [mem_closedBall, dist_zero_right]
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hs
  rw [Ultrafilter.coe_map] at hy
  exact tendsto_nhds_limUnder ⟨y, hy⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Candidate solution selected by compactness. -/
def evolution (V : Fin 3 → ℝ → E → E) (F : ℝ → E → ℝ) (a t : ℝ) (x : E) : ℝ :=
  limUnder mesh (fun r => sample V F a r t x)

variable {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ} {a b s t : ℝ}

/-- The candidate has zero initial value. -/
theorem evolution_initial (V : Fin 3 → ℝ → E → E) (F : ℝ → E → ℝ) (a : ℝ) (x : E) :
    evolution V F a a x = 0 := by
  unfold evolution
  apply Tendsto.limUnder_eq
  simp [sample, euler]

namespace Controlled

/-- Pointwise convergence for each fixed time and spatial point. -/
theorem tendsto_sample (c : Controlled a b V F) (ht : t ∈ Icc a b) (x : E) :
    Tendsto (fun r => sample V F a r t x) mesh (𝓝 (evolution V F a t x)) := by
  obtain ⟨B, _, h⟩ := c.euler_bound
  apply mesh_compact (B := B * c.majorant x)
  filter_upwards [mesh_small] with r hr
  rw [Real.norm_eq_abs]
  exact h _ hr _ (gridTime_mem hr.1 ht).2 x

/-- Vanishing off the spatial support passes to the limit. -/
theorem evolution_zero (c : Controlled a b V F) (ht : t ∈ Icc a b)
    (x : E) (hx : c.frame.base x ∉ c.region) : evolution V F a t x = 0 := by
  refine tendsto_nhds_unique (c.tendsto_sample ht x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [mesh_small] with r hr
  exact (c.euler_zero r _ (gridTime_mem hr.1 ht).2 x hx).symm

variable [FiniteDimensional ℝ E]

/-- Local convergence, uniformly over nearby points and nodes. The neighbourhood
is chosen before the mesh is refined. -/
theorem near_limit (c : Controlled a b V F) (ht : t ∈ Icc a b) (x : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in mesh, ∀ n : ℕ, node a r n ≤ b →
      |node a r n - t| ≤ δ → ∀ y, ‖y - x‖ ≤ δ →
      |euler V F a r n y - evolution V F a t x| ≤ ε := by
  obtain ⟨B, hB, hx⟩ := c.space_lipschitz x
  obtain ⟨C, hC, ht'⟩ := c.time_lipschitz x
  let δ := min 1 (ε / 2 / (B + 2 * C))
  have hδ : 0 < δ := by unfold δ; positivity
  have hle : (B + 2 * C) * δ ≤ ε / 2 :=
    (le_div_iff₀' (by positivity : 0 < B + 2 * C)).mp (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  have hf := tendsto_gridTime ht.1 |>.mono_left mesh_le
  filter_upwards [mesh_small, Metric.tendsto_nhds.mp hf δ hδ,
    Metric.tendsto_nhds.mp (c.tendsto_sample ht x) (ε / 2) (by positivity)]
      with r hr hrt hru n hn hnt y hy
  rw [Real.dist_eq] at hrt hru
  have hgrid : |node a r n - gridTime a r t| ≤ δ + δ :=
    (abs_sub_le _ t _).trans (add_le_add hnt ((abs_sub_comm _ _).trans_le hrt.le))
  have h₁ := (hx _ hr _ hn _ (hy.trans (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_left hy hB.le)
  have h₂ := (ht' _ hr n _ hn (gridTime_mem hr.1 ht).2).trans
    (mul_le_mul_of_nonneg_left hgrid hC.le)
  change |euler V F a r n x - sample V F a r t x| ≤ C * (δ + δ) at h₂
  exact (abs_sub_le _ (euler V F a r n x) _).trans
    ((add_le_add h₁ ((abs_sub_le _ (sample V F a r t x) _).trans
      (add_le_add h₂ hru.le))).trans (by linarith only [hle]))

/-- Joint continuity of the limit, including at the endpoints of the slab. -/
theorem evolution_continuousOn (c : Controlled a b V F) :
    ContinuousOn (fun p : ℝ × E => evolution V F a p.1 p.2) (Icc a b ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t, x⟩ ht ε hε
  obtain ⟨δ, hδ, h⟩ := c.near_limit ht.1 x (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  rintro ⟨s, y⟩ hs hnear
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hnear
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto
    (((c.tendsto_sample hs.1 y).sub_const (evolution V F a t x)).abs) ?_) (half_lt_self hε)
  have ht' := (tendsto_gridTime hs.1.1).mono_left mesh_le
  filter_upwards [mesh_small, h, Metric.tendsto_nhds.mp ht' (δ / 2) (half_pos hδ)]
    with r hr hb ht''
  rw [Real.dist_eq] at ht''
  have h₁ : |gridTime a r s - t| ≤ δ := (abs_sub_le _ s _).trans
    ((add_le_add ht''.le hnear.1.le).trans_eq (add_halves _))
  exact hb _ (gridTime_mem hr.1 hs.1).2 h₁ y (hnear.2.le.trans (half_le_self hδ.le))

end Controlled
end Landau.Linear
