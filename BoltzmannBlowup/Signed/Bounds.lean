module

public import BoltzmannBlowup.Regularity.Estimate

/-!
# Uniform estimates for the undamped iterates

In §2.5 following (2.7), `eq:product`, the time integration absorbs the
terms with all derivatives on one input. `SignedScheme.good` proves the
corresponding bound on mixed forward differences, simultaneously over the
entire sequence. We work in characteristic coordinates and use an exponential
time weight with an explicit rate. Passing to derivatives does not cost
another power of the velocity.

Main declarations `good_zero`, `good_step` and `good`.
-/

@[expose] public section

open Set MeasureTheory

namespace BoltzmannBlowup.Regular

/-- The properties of the signed Picard iteration used in the phase estimates. -/
structure SignedScheme (k : Kernel) (d T : ℝ) (F : ℕ → Field) : Prop where
  /-- The amplitude is nonnegative. -/
  nonneg : 0 ≤ d
  /-- Start the iteration at zero. -/
  zero : ∀ t ∈ Icc 0 T, ∀ z, F 0 t z = 0
  /-- All iterates stay in the weighted ball. -/
  bound : ∀ i, ∀ t ∈ Icc 0 T, ∀ z, |F i t z| ≤
    2 * d * (profile k z.2 * Real.exp (-‖Y z‖ ^ 2))
  /-- Both collision forms exist on each pre-focus slice. -/
  pair : ∀ i, ∀ t ∈ Icc 0 T, PairIntegrable k (F i) t
  /-- The source is integrable on each initial segment of a free line. -/
  integrable : ∀ i, ∀ t ∈ Icc 0 T, ∀ z,
    IntegrableOn (fun u => collision k (F i) u z) (Icc 0 t)
  /-- The undamped integral equation from one iterate to the next. -/
  step : ∀ i, ∀ t ∈ Icc 0 T, ∀ z, F (i+1) t z =
    datum k d z.1 z.2 + ∫ u in Icc 0 t, collision k (F i) u z

variable {k : Kernel} {T d : ℝ} {F : ℕ → Field} {n : ℕ}

namespace SignedScheme

/-- Every mixed difference vanishes at the zeroth iterate. -/
theorem diff_zero (hF : SignedScheme k d T F) {t : ℝ} (ht : t ∈ Icc 0 T)
    (l : List Phase) (z : Phase) : diff (F 0 t) l z = 0 := by
  induction l generalizing z with
  | nil => exact hF.zero t ht z
  | cons x l ih => simp only [diff, ih, sub_zero]

/-- Exact mixed difference recursion on every free line. -/
theorem diff_step (hF : SignedScheme k d T F) (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (l : List Phase) (z : Phase) :
    diff (F (i+1) t) l z = diff (fun p => datum k d p.1 p.2) l z +
      ∫ u in Icc 0 t, diff (collision k (F i) u) l z := by
  rw [funext (hF.step i t ht), diff_add,
    diff_integral (F := collision k (F i)) (hF.integrable i t ht)]

/-- The weighted ball suffices at order zero. -/
theorem good_zero (hF : SignedScheme k d T F) : UniformGood k T F 0 := by
  intro c _ hc'
  obtain ⟨A, ha, hA⟩ := weight_compare k 0 hc'
  have hd : 0 ≤ 2 * d := mul_nonneg (by norm_num) hF.nonneg
  refine ⟨2 * d * A, mul_nonneg hd ha.le, fun i t ht l hl _ z => ?_⟩
  rw [List.length_eq_zero_iff.mp hl, List.map_nil, List.prod_nil, mul_one, mul_assoc (2 * d)]
  have h := hA t ht.1 z
  rw [pow_zero, mul_one] at h
  exact (hF.bound i t ht z).trans (mul_le_mul_of_nonneg_left h hd)

/-- The weighted Volterra induction at a fixed order. Only the lower
orders enter the choice of the exponential damping rate. -/
theorem good_step (hF : SignedScheme k d T F) (hT : T < 1)
    (ih : ∀ j : ℕ, j < n ∨ j = 0 → UniformGood k T F j) : UniformGood k T F n := by
  intro c hc hc'
  obtain ⟨A, ha, hA⟩ := datum_diff k d n hc hc'
  obtain ⟨B, hb, hB⟩ := uniform_lower_estimate hT hc hc' ih
  obtain ⟨C, hc₀, hC⟩ := uniform_collision_estimate k hT hc n hb
  let K := dampingRate C
  let D := 2 * A + B
  have hd : 0 ≤ D := by unfold D; positivity
  have hk : 0 ≤ K := damping_nonneg hc₀
  have he (i : ℕ) : ∀ t ∈ Icc 0 T, Estimate k (F i) n c 0 (D * Real.exp (K*t)) t := by
    induction i with
    | zero =>
      intro t ht l _ _ z
      rw [hF.diff_zero ht, abs_zero, add_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg _)) (Z_pos ..).le
    | succ i hprev =>
      intro t ht l hn hs z
      have hp := prod_nonneg l
      have h₁ (u : ℝ) (hu : u ∈ Icc 0 t) :
          |diff (collision k (F i) u) l z| ≤
            C * (D * Real.exp (K*u) + B) * (l.map norm).prod * QWeight k n c u z := by
        have hU : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
        simpa only [add_zero] using hC _ u hU.2 (hF.pair i u hU) (hB i u hU)
          0 _ le_rfl (by positivity) (hprev u hU) l hn hs z
      have h₂ := damping_integral hc₀ hb hd hp ht.1 z h₁
      have h₃ : |diff (fun p => datum k d p.1 p.2) l z| ≤
          A * Real.exp (K*t) * (l.map norm).prod * Z k n c t z := by
        refine (hA t ⟨ht.1, ht.2.trans hT.le⟩ l hn hs z).trans ?_
        have he' := Real.one_le_exp_iff.mpr (mul_nonneg hk ht.1)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha he') hp) (Z_pos ..).le
      rw [hF.diff_step i ht, add_zero]
      exact (abs_add_le _ _).trans
        ((add_le_add h₃ h₂).trans_eq (by unfold D K; ring))
  refine ⟨D * Real.exp K, by positivity, fun i t ht l hn hs z => ?_⟩
  have hh := he i t ht l hn hs z
  rw [add_zero] at hh
  refine hh.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right hk (ht.2.trans hT.le))) hd) (prod_nonneg _)) (Z_pos ..).le

/-- Uniform estimates for signed iterates at all phase orders. -/
theorem good (hF : SignedScheme k d T F) (hT : T < 1) (n : ℕ) : UniformGood k T F n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply hF.good_step hT
    rintro j (hj | rfl)
    · exact ih j hj
    · exact hF.good_zero

end SignedScheme

end BoltzmannBlowup.Regular
