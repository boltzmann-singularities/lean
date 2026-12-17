module

public import Landau.Limit.Bounds

/-!
# Simultaneous compactness in the cut-off index

For §3.3 we first choose a common ultrafilter at infinity. Compactness
in each finite-dimensional space of multilinear maps supplies pointwise
limits. Finite nets upgrade this to uniform convergence on each cylinder.
Finally we take a single ordinary sequence on which every derivative
converges locally uniformly. This last step permits the use of the
sequential dominated convergence theorem for the Coulomb integral.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology

namespace Landau.Limit

/-- Approximations with unbounded indices, up to their increasing horizons. -/
structure Family (ε : ℝ) (C : ℕ → ℝ) where
  /-- Index of the spatial truncation and reciprocal delay. -/
  index : ℕ → ℕ
  /-- Each successive tail eventually reaches any fixed index. -/
  growth : Tendsto index atTop atTop
  /-- Solutions of the delay problems. -/
  f : ℕ → ℝ → Phase → ℝ
  /-- Common estimates on the respective horizons. -/
  valid : ∀ r, UniformApproximation ε (index r) (horizon (index r)) C (f r)

/-- A family for which the spatial jets converge uniformly on every bounded
closed cylinder before time one. -/
structure Convergent (ε : ℝ) (C : ℕ → ℝ) extends Family ε C where
  /-- Limiting multilinear maps for every order. -/
  z : ∀ k, ℝ × Phase → Jet k
  /-- Joint locally uniform convergence in time and space. -/
  conv : ∀ k T R, T < 1 →
    TendstoUniformlyOn (fun r => jet k (f r)) (z k) atTop (box T R)

variable {ε T : ℝ} {C : ℕ → ℝ}

/-- Every closed pre-focusing slab is eventually covered. -/
theorem Family.covers (X : Family ε C) (hT : T < 1) :
    ∀ᶠ r in atTop, T ≤ horizon (X.index r) :=
  (tendsto_horizon.comp X.growth).eventually_const_le hT

private def U : Ultrafilter ℕ := Ultrafilter.of atTop

private theorem U_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

private def limitJet (X : Family ε C) (k : ℕ) (p : ℝ × Phase) : Jet k :=
  limUnder U (fun r => jet k (X.f r) p)

private theorem finiteJet (k : ℕ) : FiniteDimensional ℝ (Jet k) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Phase ℝ).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    let : FiniteDimensional ℝ (Jet k) := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (n := k) (fun _ => Phase) ℝ).symm.toLinearEquiv.finiteDimensional

private theorem compact_limit (X : Family ε C) (k : ℕ) {R : ℝ} (hT : T < 1)
    {p : ℝ × Phase} (hp : p ∈ box T R) :
    Tendsto (fun r => jet k (X.f r) p) U (𝓝 (limitJet X k p)) := by
  let := finiteJet k
  let := FiniteDimensional.proper ℝ (Jet k)
  let F := fun r => jet k (X.f r) p
  have hs : closedBall (0 : Jet k) (jetBound k T R (C k)) ∈ U.map F := by
    rw [Ultrafilter.mem_map]
    filter_upwards [(X.covers hT).filter_mono U_le] with r hr
    change F r ∈ closedBall _ _
    rw [mem_closedBall, dist_zero_right]
    exact norm_jet (g := X.f r) hT hp.1 hp.2
      ((X.valid r).norm _ _ (Icc_subset_Icc_right hr hp.1))
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hs
  rw [Ultrafilter.coe_map] at hy
  exact tendsto_nhds_limUnder ⟨y, hy⟩

private theorem uniform_limit (X : Family ε C) (k : ℕ) (hT : T < 1) (R : ℝ) :
    TendstoUniformlyOn (fun r => jet k (X.f r)) (limitJet X k) U (box T R) := by
  obtain ⟨B, hB, h⟩ := jet_lipschitz hT R ε C k
  have hl (p) (hp : p ∈ box T R) (q) (hq : q ∈ box T R) :
      dist (limitJet X k p) (limitJet X k q) ≤ B * dist p q := by
    apply le_of_tendsto ((compact_limit X k hT hp).dist (compact_limit X k hT hq))
    filter_upwards [(X.covers hT).filter_mono U_le] with r hr
    exact h (X.valid r) hr p hp q hq
  rw [tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨s, hs, hfin, hcover⟩ :=
    (compact_box T R).finite_cover_balls (show 0 < δ / 3 / B by positivity)
  have hnet : ∀ᶠ r in U, ∀ q ∈ s, dist (jet k (X.f r) q) (limitJet X k q) < δ / 3 :=
    (eventually_all_finite hfin).mpr fun q hq =>
      tendsto_nhds.mp (compact_limit X k hT (hs hq)) (δ / 3) (by positivity)
  filter_upwards [(X.covers hT).filter_mono U_le, hnet] with r hr hn p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hcover hp)
  have hsmall : B * dist p q < δ / 3 := (lt_div_iff₀' hB).mp (mem_ball.mp hpq)
  have h₁ := (hl p hp q (hs hq)).trans_lt hsmall
  have h₂ := (h (X.valid r) hr p hp q (hs hq)).trans_lt hsmall
  have h₃ := hn q hq
  calc
    _ ≤ dist (limitJet X k p) (limitJet X k q) +
        (dist (jet k (X.f r) q) (limitJet X k q) +
         dist (jet k (X.f r) p) (jet k (X.f r) q)) := by
      rw [dist_comm (jet k (X.f r) q), dist_comm (jet k (X.f r) p) (jet k (X.f r) q)]
      exact (dist_triangle _ (limitJet X k q) _).trans
        (add_le_add le_rfl (dist_triangle _ (jet k (X.f r) q) _))
    _ < δ := by linarith

/-- Diagonalisation over orders and an exhaustion by compact cylinders.
Retain the cofinal indices so convergence can be transferred to a strict
subsequence of the given family. -/
theorem Family.extract_cofinal (X : Family ε C) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∃ Y : Convergent ε C,
      Y.index = X.index ∘ a ∧ Y.f = X.f ∘ a := by
  have htend : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop 1
  have h (m : ℕ) : ∃ r : ℕ, m ≤ r ∧ ∀ k ≤ m, ∀ p ∈ box (horizon m) m,
      dist (limitJet X k p) (jet k (X.f r) p) < 1 / ((m : ℝ) + 1) := by
    have ha : ∀ᶠ r in U, ∀ k ∈ Finset.range (m + 1), ∀ p ∈ box (horizon m) m,
        dist (limitJet X k p) (jet k (X.f r) p) < 1 / ((m : ℝ) + 1) :=
      (eventually_all_finset _).mpr fun k _ =>
        tendstoUniformlyOn_iff.mp (uniform_limit X k (horizon_mem m).2 m) _ (by positivity)
    obtain ⟨r, hr, hs⟩ := (((eventually_ge_atTop m).filter_mono U_le).and ha).exists
    exact ⟨r, hr, fun k hk => hs k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  choose a ha hu using h
  have hag : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  refine ⟨a, hag, ⟨⟨X.index ∘ a, X.growth.comp hag, X.f ∘ a, fun r => X.valid (a r)⟩,
    limitJet X, fun k T R hT => ?_⟩, rfl, rfl⟩
  rw [tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [eventually_ge_atTop k, tendsto_horizon.eventually_const_le hT,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    htend.eventually_lt_const hδ] with m hm ht hR hδ' p hp
  exact (hu m k hm p ⟨Icc_subset_Icc_right ht hp.1, closedBall_subset_closedBall hR hp.2⟩).trans hδ'

/-- A convergent family for passage to the limit in the equation. -/
theorem Family.extract (X : Family ε C) : Nonempty (Convergent ε C) := by
  obtain ⟨_, _, Y, _, _⟩ := X.extract_cofinal
  exact ⟨Y⟩

end Landau.Limit
