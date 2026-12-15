module

public import BoltzmannBlowup.Regularity.Volterra

/-!
# Uniform phase estimates for the solution

For §2.5, `eq:product` (2.7), we estimate phase differences of the actual
solution along characteristics. The lower orders are controlled inductively,
including bounded changes of position and velocity. The scalar time estimate
then closes the top order. No compactness argument for the iterates is needed.
The induction in `good_step` gives `good_all`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Regular

/-- The uniform estimate for all mixed differences at one order. -/
def Good (k : Kernel) (T : ℝ) (F : Field) (n : ℕ) : Prop :=
  ∀ c : ℝ, 1 / 2 ≤ c → c < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase,
    l.length = n → Small l → ∀ z : Phase,
    |diff (F t) l z| ≤ C * (l.map norm).prod * Z k n c t z

variable {k : Kernel} {d T c δ D B t : ℝ} {f : Gas} {n : ℕ} {F : Field}

/-- The zeroth order estimate follows from (2.6). -/
theorem good_zero (hf : IsMildFixedPoint k d f) : Good k T (moving f) 0 := by
  intro c _ hc'
  obtain ⟨C,hC,h⟩ := moving_Z hf hc'
  refine ⟨C,hC,fun t ht l hl _ z => ?_⟩
  rw [List.length_eq_zero_iff.mp hl, List.map_nil, List.prod_nil, mul_one]
  exact h t ht.1 z

/-- A mixed difference bound with one constant for every member of
a family, as in the signed iteration of §2.5. -/
def UniformGood {ι : Type*} (k : Kernel) (T : ℝ) (G : ι → Field) (n : ℕ) : Prop :=
  ∀ c : ℝ, 1 / 2 ≤ c → c < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc 0 T,
    ∀ l : List Phase, l.length = n → Small l → ∀ z : Phase,
    |diff (G i t) l z| ≤ C * (l.map norm).prod * Z k n c t z

/-- Bounds of all lower orders give a common bound for the terms at
shifted arguments in the finite-difference product rule. -/
theorem uniform_lower_estimate {ι : Type*} {G : ι → Field} (hT : T < 1) (hc : 1 / 2 ≤ c) (hc' : c < 1)
    (ih : ∀ j : ℕ, j < n ∨ j = 0 → UniformGood k T G j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ t ∈ Icc 0 T, Lower k (G i) n c B t := by
  obtain ⟨c', hlo, hhi⟩ := exists_between hc'
  have h (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ (j < n ∨ j = 0 → ∀ i, ∀ t ∈ Icc 0 T, ∀ l : List Phase,
      l.length = j → Small l → ∀ z s : Phase, ‖s‖ ≤ (n : ℝ) →
      |diff (G i t) l (z+s)| ≤ A * (l.map norm).prod * Z k j c t z) := by
    by_cases hj : j < n ∨ j = 0
    · obtain ⟨U, hu, hu'⟩ := ih j hj c' (hc.trans hlo.le) hhi
      obtain ⟨V, hv, hv'⟩ := Z_shift k j (Nat.cast_nonneg n) hc hlo hhi.le
      refine ⟨U*V,by positivity, fun _ i t ht l hl hs z s hs' => (hu' i t ht l hl hs _).trans ?_⟩
      have h₁ := hv' t ⟨ht.1,ht.2.trans hT.le⟩ z s hs'
      exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu (prod_nonneg l))).trans_eq (by ring)
    · exact ⟨0,le_rfl,fun hj' => (hj hj').elim⟩
  choose A hA ha using h
  obtain ⟨C,hC⟩ := ((Set.finite_Iic n).image A).bddAbove
  have hle (i : ℕ) (hi : i ≤ n) : A i ≤ C := hC ⟨i,hi,rfl⟩
  refine ⟨C,(hA 0).trans (hle 0 (Nat.zero_le _)), fun i t ht l hl hs z s hs' => ?_⟩
  refine (ha l.length hl i t ht l rfl hs z s hs').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hle _ (by omega)) (prod_nonneg _)) (Z_pos ..).le

/-- Combine all strictly lower orders, allowing translations of the
corresponding factors from the finite-difference product rule. -/
theorem lower_estimate (hT : T < 1) (hc : 1 / 2 ≤ c) (hc' : c < 1)
    (ih : ∀ j : ℕ, j < n ∨ j = 0 → Good k T F j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, Lower k F n c B t := by
  have H : ∀ j : ℕ, j < n ∨ j = 0 → UniformGood k T (fun _ : Unit => F) j := by
    intro j hj c' h₁ h₂
    obtain ⟨C, hC, h⟩ := ih j hj c' h₁ h₂
    exact ⟨C, hC, fun _ => h⟩
  obtain ⟨B, hB, h⟩ := uniform_lower_estimate hT hc hc' H
  exact ⟨B, hB, h ()⟩

/-- A finite regularised bound follows from (2.6) without cancellation. -/
theorem estimate_seed (hf : IsMildFixedPoint k d f) (hT : T < 1) (n : ℕ)
    (hc : 1 / 2 ≤ c) (hc' : c < 1) (hδ : 0 < δ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 T,
      Estimate k (moving f) n c δ (D * Real.exp (K*t)) t := by
  obtain ⟨c', hlo, hhi⟩ := exists_between hc'
  obtain ⟨A,hA,ha⟩ := moving_Z hf hhi
  obtain ⟨B,hB,hb⟩ := Z_shift k 0 (Nat.cast_nonneg n) hc hlo hhi.le
  refine ⟨2 ^ n * (A * B) / δ,by positivity,fun t ht l hl hs z => ?_⟩
  have h₁ : Z k 0 c t z ≤ Z k n c t z := by
    unfold Z orderWeight
    have hw : 1 ≤ radius z ^ cost k := Real.one_le_rpow (radius_one z) (cost_range k).1
    rw [pow_zero]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (one_le_pow₀ hw)
      (pow_nonneg (radius_pos _).le _)) (Real.exp_pos _).le
  have h₂ (s : Phase) (hs' : ‖s‖ ≤ (l.length : ℝ)) :
      |moving f t (z+s)| ≤ A * (B * Z k n c t z) := by
    rw [hl] at hs'
    refine (ha t ht.1 (z+s)).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact (hb t ⟨ht.1,ht.2.trans hT.le⟩ z s hs').trans (mul_le_mul_of_nonneg_left h₁ hB.le)
  refine (diff_gross (moving f t) l hs z h₂).trans ?_
  rw [hl]
  have hh := prod_nonneg l
  have hp := Z_pos k n c t z
  have h₃ := Real.one_le_exp_iff.mpr (mul_nonneg hK ht.1)
  calc
    _ = 2 ^ n * (A * B) / δ * 1 * δ * Z k n c t z := by field_simp
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hh

/-- Mixed differences of the nonlinear remainder. -/
theorem residue_integral (hf : IsMildFixedPoint k d f)
    (ht : t ∈ Icc (0 : ℝ) 2) (l : List Phase) (z : Phase) :
    diff (residue k d f t) l z = ∫ u in Icc 0 t, diff (collision k (moving f) u) l z := by
  have h : residue k d f t = fun w => ∫ u in Icc 0 t, collision k (moving f) u w := by
    funext w
    rw [residue, moving_equation hf ht, add_sub_cancel_left]
  rw [h]
  exact diff_integral (F := collision k (moving f)) (collision_integrable hf ht.2) l z

/-- Induction step for the solution, using the integral estimate to close
the terms carrying all the phase increments. -/
theorem good_step (hf : IsMildFixedPoint k d f) (hT : T < 1)
    (ih : ∀ j : ℕ, j < n ∨ j = 0 → Good k T (moving f) j) :
    Good k T (moving f) n := by
  intro c hc hc'
  obtain ⟨A,ha,hA⟩ := datum_diff k d n hc hc'
  obtain ⟨B,hb,hB⟩ := lower_estimate hT hc hc' ih
  obtain ⟨C,hc₀,hC⟩ := collision_estimate hf hT hc n hb
  let K := dampingRate C
  have hk : 0 ≤ K := damping_nonneg hc₀
  let S := fun δ : ℝ => {D : ℝ | 0 ≤ D ∧ ∀ t ∈ Icc 0 T,
    Estimate k (moving f) n c δ (D * Real.exp (K*t)) t}
  have hi (δ : ℝ) (hδ : 0 < δ) (D : ℝ) (hD : D ∈ S δ) :
      A + (D + B)/2 ∈ S δ := by
    obtain ⟨hd, h⟩ := hD
    refine ⟨by positivity, fun t ht l hn hs z => ?_⟩
    let P := (l.map norm).prod + δ
    have hp : 0 ≤ P := add_nonneg (prod_nonneg l) hδ.le
    have h₁ (u : ℝ) (hu : u ∈ Icc 0 t) :
        |diff (collision k (moving f) u) l z| ≤
          C * (D * Real.exp (K*u) + B) * P * QWeight k n c u z := by
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
      exact hC u huT.2 (hB _ huT) δ _ hδ.le (by positivity) (h u huT) l hn hs z
    have h₂ : |diff (residue k d f t) l z| ≤
        (D + B)/2 * Real.exp (K*t) * P * Z k n c t z := by
      rw [residue_integral hf ⟨ht.1,by linarith only [ht.2,hT]⟩]
      exact damping_integral hc₀ hb hd hp ht.1 z h₁
    have h₃ : |diff (fun p => datum k d p.1 p.2) l z| ≤ A * Real.exp (K*t) * P * Z k n c t z := by
      refine (hA t ⟨ht.1, ht.2.trans hT.le⟩ l hn hs z).trans ?_
      have he := Real.one_le_exp_iff.mpr (mul_nonneg hk ht.1)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_mul_of_one_le_right ha he) (le_add_of_nonneg_right hδ.le)
          (prod_nonneg _) (by positivity)) (Z_pos ..).le
    have he : moving f t = fun p => datum k d p.1 p.2 + residue k d f t p := by
      funext p
      unfold residue
      ring
    rw [he,diff_add]
    exact (abs_add_le _ _).trans ((add_le_add h₃ h₂).trans_eq (by unfold P; ring))
  let M := (2*A + B + 2) * Real.exp K
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨M,hm, fun t ht l hn hs z => ?_⟩
  have hδ₀ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := ((hδ₀.const_add (l.map norm).prod).const_mul M).mul_const (Z k n c t z)
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_mem_nhdsWithin] with δ hδ
  have hp : 0 < δ := hδ
  have hne : (S δ).Nonempty := estimate_seed hf hT n hc hc' hp hk
  obtain ⟨D,⟨hd,h⟩,hle⟩ := improve_constant hne (fun _ hx => hx.1) (hi δ hp)
  refine (h t ht l hn hs z).trans ?_
  have h₁ : D * Real.exp (K * t) ≤ M :=
    mul_le_mul hle (Real.exp_le_exp.mpr (mul_le_of_le_one_right hk (ht.2.trans hT.le)))
      (Real.exp_pos _).le (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (add_nonneg (prod_nonneg _) hp.le)) (Z_pos ..).le

/-- All finite orders of mixed phase differences are bounded uniformly
on a closed time slab strictly before focusing. -/
theorem good_all (hf : IsMildFixedPoint k d f) (hT : T < 1) (n : ℕ) :
    Good k T (moving f) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply good_step hf hT
    intro i hi
    rcases hi with hi | rfl
    · exact ih i hi
    · exact good_zero hf

end BoltzmannBlowup.Regular
