module

public import BoltzmannBlowup.Regularity.SharpCollision

/-!
# Removing the temporary losses in the phase estimates

For the bounds of §2.5 after `eq:product` (2.7), `sharp_all` and
`sharp_collision_all` recover the logarithmic profiles and widths at
every order. In the induction step, one extra profile from the previous
collision absorbs a power of the bracket. This finite repetition takes
place both on the solution and on the family of signed iterates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace BoltzmannBlowup.Regular

variable {k : Kernel} {T d c : ℝ} {f : Gas} {n m : ℕ}

/-- A family closed under taking the previous input of the integrated
equation, with a uniform rough difference bound. A zero seed is allowed. -/
structure PhaseFamily {ι : Type*} (k : Kernel) (d T : ℝ) (F : ι → Field) : Prop where
  /-- Nonnegative amplitude. -/
  nonneg : 0 ≤ d
  /-- Uniform envelope along free characteristics. -/
  bound : ∀ i, ∀ t ∈ Icc 0 T, ∀ z, |F i t z| ≤
    2 * d * (profile k z.2 * Real.exp (-‖Y z‖ ^ 2))
  /-- Absolute convergence of both forms at every time. -/
  pair : ∀ i, ∀ t ∈ Icc 0 T, PairIntegrable k (F i) t
  /-- The estimates with temporary polynomial losses. -/
  rough : ∀ n : ℕ, UniformGood k T F n
  /-- At every order, the difference is zero or satisfies the recurrence. -/
  step : ∀ i, ∀ t ∈ Icc 0 T, ∀ l : List Phase, ∀ z, diff (F i t) l z = 0 ∨
    ∃ j, diff (F i t) l z = diff (fun p => datum k d p.1 p.2) l z +
      ∫ u in Icc 0 t, diff (collision k (F j) u) l z

variable {ι : Type*} {G : ι → Field}

private theorem sharp_zero (hf : PhaseFamily k d T G) (h₀ : 0 ≤ T) :
    UniformSharp k T G 0 0 := by
  intro c _ hc
  have hd := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hf.nonneg
  refine ⟨2*d,hd,fun i t ht l hl _ z => ?_⟩
  rw [List.length_eq_zero_iff.mp hl]
  simp only [diff,List.map_nil,List.prod_nil,sharpWeight,tailOrder,pow_zero,mul_one]
  refine (hf.bound i t ht z).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (profile_pos ..).le) hd)
  linarith only [mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith only [hc,h₀]) (sq_nonneg ‖Y z‖)]

/-- The additional tail absorbs a power of the bracket at the top order. -/
theorem sharp_absorb (k : Kernel) (n m : ℕ) (c : ℝ) (z : Phase) :
    profile k z.2 * sharpWeight k n (m+1) c z ≤ sharpWeight k n m c z := by
  have h : profile k z.2 * bracket z.2 ≤ 1 := by
    rw [← le_div_iff₀ (bracket_pos _)]
    exact (profile_le_cubic k z.2).trans (one_div_le_one_div_of_le (bracket_pos _)
      (le_self_pow₀ (bracket_one _) (by decide)))
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (sharpWeight_pos ..).le h)
  unfold sharpWeight tailOrder
  rw [pow_succ]
  ring

private theorem sharp_lower (k : Kernel) (n m : ℕ) (c : ℝ) (z : Phase) :
    sharpWeight k n 0 c z ≤ sharpWeight k n m c z := by
  have hp := profile_pos k z.2
  have hd : 0 < width k z.2 := radial_pos k (bracket_pos z.2)
  unfold sharpWeight tailOrder
  rw [pow_zero]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ (bracket_one _))
    (by positivity)) (Real.exp_pos _).le

private theorem sharp_improve (hf : PhaseFamily k d T G) (h₀ : 0 ≤ T) (hT : T < 1)
    (hn : 0 < n) (hi : ∀ i < n, UniformSharp k T G i 0)
    (hm : UniformSharp k T G n (m+1)) : UniformSharp k T G n m := by
  let e := fun i : ℕ => if i = n then m+1 else 0
  have h (i : ℕ) (h' : i ≤ n) : UniformSharp k T G i (e i) := by
    rcases h'.eq_or_lt with rfl|hlt
    · simpa [e] using hm
    · simpa [e,hlt.ne] using hi i hlt
  have he (i j : ℕ) (hij : i+j=n) : e i + e j ≤ m+1 := by
    unfold e
    split_ifs <;> omega
  intro c hc hc'
  obtain ⟨A,hA,ha⟩ := sharp_datum k d n hc (by linarith only [hc',h₀])
  obtain ⟨B,hB,hb⟩ := uniform_sharp_collision hf.pair h₀ hT hc hc' h he
  refine ⟨A+B,by positivity,fun r t ht l hl hs z => ?_⟩
  rcases hf.step r t ht l z with hzero|⟨a,hstep⟩
  · rw [hzero,abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg _)) (sharpWeight_pos ..).le
  have hp := prod_nonneg l
  have hr : |∫ u in Icc 0 t, diff (collision k (G a) u) l z| ≤
      B * (l.map norm).prod * sharpWeight k n m c z := by
    rw [← Real.norm_eq_abs]
    have hb' (u : ℝ) (hu : u ∈ Icc 0 t) : ‖diff (collision k (G a) u) l z‖ ≤
        B * (l.map norm).prod * sharpWeight k n m c z := by
      rw [Real.norm_eq_abs]
      exact (hb a u ⟨hu.1,hu.2.trans ht.2⟩ l hl hs z).trans (mul_le_mul_of_nonneg_left
        (sharp_absorb k n m c z) (by positivity))
    refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hb').trans ?_
    rw [Real.volume_real_Icc_of_le ht.1,sub_zero]
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (sharpWeight_pos ..).le)
      (ht.2.trans hT.le)
  have hd := (ha l hl hs z).trans (mul_le_mul_of_nonneg_left
    (sharp_lower k n m c z) (by positivity))
  rw [hstep]
  exact (abs_add_le _ _).trans ((add_le_add hd hr).trans_eq (by ring))

/-- The exact logarithmic phase bound, uniformly for every finite order. -/
theorem PhaseFamily.sharp (hf : PhaseFamily k d T G) (h₀ : 0 ≤ T) (hT : T < 1) (n : ℕ) :
    UniformSharp k T G n 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · exact hn.symm ▸ sharp_zero hf h₀
    have h (m : ℕ) (hm : UniformSharp k T G n m) : UniformSharp k T G n 0 := by
      induction m with
      | zero => exact hm
      | succ m him => exact him (sharp_improve hf h₀ hT (Nat.pos_of_ne_zero hn) ih hm)
    exact h _ (uniform_sharp_seed h₀ hT (hf.rough n))

/-- The exact logarithmic phase bound, uniformly for every finite order. -/
theorem sharp_all (hf : IsMildFixedPoint k d f) (h₀ : 0 ≤ T) (hT : T < 1) (n : ℕ) :
    Sharp k T (moving f) n 0 := by
  let G := fun _ : Unit => moving f
  have hG : PhaseFamily k d T G := by
    refine ⟨by linarith only [hf.1.radius_nonneg], fun _ t _ => moving_bound hf t,
      fun _ _ ht => integrable_pair hf (ht.2.trans_lt hT), ?_, ?_⟩
    · intro j c hc hc'
      obtain ⟨C, hC, H⟩ := good_all hf hT j c hc hc'
      exact ⟨C, hC, fun _ => H⟩
    · intro _ t ht l z
      right
      refine ⟨(), ?_⟩
      have ht' : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith only [ht.2, hT]⟩
      change diff (moving f t) l z = _
      rw [funext (moving_equation hf ht'), diff_add,
        diff_integral (F := collision k (moving f)) (collision_integrable hf ht'.2)]
  exact (hG.sharp h₀ hT n).apply ()

/-- Both velocity tails are retained at every order of the collision operator. -/
theorem sharp_collision_all (hf : IsMildFixedPoint k d f) (h₀ : 0 ≤ T) (hT : T < 1)
    (n : ℕ) (hc : 1/4 ≤ c) (hc' : c < (7-T)/8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = n → Small l → ∀ z,
      |diff (collision k (moving f) t) l z| ≤
        C * (l.map norm).prod * (profile k z.2 * sharpWeight k n 0 c z) :=
  sharp_collision (e := fun _ => 0) hf h₀ hT hc hc' (fun i _ => sharp_all hf h₀ hT i)
    (fun _ _ _ => le_rfl)

end BoltzmannBlowup.Regular
