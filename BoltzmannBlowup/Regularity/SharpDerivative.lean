module

public import BoltzmannBlowup.Regularity.Solution
public import BoltzmannBlowup.Regularity.SharpEstimate

/-!
# Sharp bounds for phase derivatives

In §2.5 after `eq:product` (2.7), the exact tail bounds can be obtained
by taking one limit at a time in the mixed increments. `Cascade.jet_bound`
preserves any pointwise majorant in this passage. `moving_derivative` and
`collision_derivative` apply it to the phase derivatives of the solution
and of the full collision integral in characteristic coordinates.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Regular

variable {k : Kernel} {T t d : ℝ} {f : Gas} {F U : Field}

/-- Every mixed phase derivative of a generated field agrees with
another field of the family on the slab. -/
theorem Cascade.jet_member (hu : Cascade F U) (hj : PhaseJets T F) (hT : T < 1)
    (l : List Phase) : ∃ V, Cascade F V ∧ ∀ t ∈ Icc 0 T, jet U l t = V t := by
  induction l with
  | nil => exact ⟨U,hu,fun _ _ => rfl⟩
  | cons v l ih =>
    obtain ⟨V,hV,he⟩ := ih
    obtain ⟨W,hW,hd⟩ := hV.phase hj hT v
    refine ⟨W,hW,fun t ht => funext fun z => ?_⟩
    change lineDeriv ℝ (jet U l t) z v = W t z
    rw [he t ht,(hd t ht z).lineDeriv]

/-- One more phase differentiation is defined pointwise on the slab. -/
theorem Cascade.jet_deriv (hu : Cascade F U) (hj : PhaseJets T F) (hT : T < 1)
    (ht : t ∈ Icc 0 T) (l : List Phase) (v z : Phase) :
    HasLineDerivAt ℝ (jet U l t) (jet U (v::l) t z) z v := by
  obtain ⟨V,hV,he⟩ := hu.jet_member hj hT l
  obtain ⟨W,_,hd⟩ := hV.phase hj hT v
  change HasLineDerivAt ℝ (jet U l t) (lineDeriv ℝ (jet U l t) z v) z v
  rw [he t ht,(hd t ht z).lineDeriv]
  exact hd t ht z

private theorem limit_difference {G : Phase → ℝ} {Q : ℝ → Phase → ℝ}
    (hq : ∀ z, Tendsto (fun r => Q r z) (𝓝[≠] 0) (𝓝 (G z))) (l : List Phase) (z : Phase) :
    Tendsto (fun r => diff (Q r) l z) (𝓝[≠] 0) (𝓝 (diff G l z)) := by
  induction l generalizing z with
  | nil => exact hq z
  | cons v l ih => exact (ih (z+v)).sub (ih z)

/-- Passing to phase derivatives does not cost any loss of weight. -/
theorem Cascade.jet_bound (hu : Cascade F U) (hj : PhaseJets T F) (hT : T < 1)
    (ht : t ∈ Icc 0 T) (j : ℕ) {C : ℝ} {W : Phase → ℝ}
    (h : ∀ l : List Phase, l.length = j → Small l → ∀ z,
      |diff (U t) l z| ≤ C * (l.map norm).prod * W z)
    (l : List Phase) (hl : l.length = j) (z : Phase) :
    |jet U l t z| ≤ C * (l.map norm).prod * W z := by
  have aux (a b : List Phase) (hb : Small b) (hn : a.length + b.length = j) (w : Phase) :
      |diff (jet U a t) b w| ≤ C * (a.map norm).prod * (b.map norm).prod * W w := by
    induction a generalizing b with
    | nil =>
      simp only [List.length_nil,zero_add] at hn
      simpa only [jet,InitialChain.mixed,List.map_nil,List.prod_nil,mul_one] using h b hn hb w
    | cons v a ih =>
      let Q := fun (r : ℝ) (y : Phase) => quotient (jet U a t) y v r
      have hq (y : Phase) : Tendsto (fun r => Q r y) (𝓝[≠] 0) (𝓝 (jet U (v::a) t y)) :=
        (hu.jet_deriv hj hT ht a v y).tendsto_slope_zero
      refine le_of_tendsto (limit_difference hq b w).abs ?_
      filter_upwards [eventually_short_step v,eventually_mem_nhdsWithin] with r hr hr'
      have hne : r ≠ 0 := hr'
      have hi := ih ((r • v)::b) (hb.cons hr) (by simp only [List.length_cons] at hn ⊢; omega)
      simp only [List.map_cons,List.prod_cons,norm_smul,Real.norm_eq_abs] at hi
      unfold Q quotient
      rw [diff_const_mul,diff_cons,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hne),
        List.map_cons,List.prod_cons]
      exact hi.trans_eq (by ring)
  simpa only [diff,List.map_nil,List.prod_nil,mul_one] using aux l [] (by simp [Small]) hl z

/-- The phase derivative estimate for the solution on the closed slab.
Here the Gaussian rate 3/4 is independent of time. -/
theorem moving_derivative (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (h₀ : 0 ≤ T) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
      |jet (moving f) l t z| ≤ C * (l.map norm).prod * sharpWeight k j 0 (3/4) z := by
  obtain ⟨C,hC,h⟩ := sharp_all hf h₀ hT j (3/4) (by norm_num) (by linarith only [hT])
  exact ⟨C,hC,fun t ht => (cascade_self _).jet_bound (moving_jets hf hc hT) hT ht j (h t ht)⟩

/-- The full collision operator has two profile factors at every
derivative order, uniformly in the slab time. -/
theorem collision_derivative (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (h₀ : 0 ≤ T) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
      |jet (collision k (moving f)) l t z| ≤
        C * (l.map norm).prod * (profile k z.2 * sharpWeight k j 0 (1/4) z) := by
  obtain ⟨C,hC,h⟩ := sharp_collision_all hf h₀ hT j (c := 1/4) le_rfl (by linarith only [hT])
  exact ⟨C,hC,fun t ht => (cascade_collision k _).jet_bound (moving_jets hf hc hT) hT ht j (h t ht)⟩

end BoltzmannBlowup.Regular
