module

public import BoltzmannBlowup.Regularity.SharpWeights

/-!
# Recovering the logarithmic velocity tails

After `eq:product` (2.7) the paper keeps both factors of the profile.
`sharpWeight` records a temporary extra power of the bracket, which
will be reduced one step at a time. `sharp_seed` starts from the rough
mixed difference estimate. `sharp_datum_uniform` uses `eq:chain` (2.1) at
the exact weight.
-/

@[expose] public section
noncomputable section

open Set Metric

namespace BoltzmannBlowup.Regular

/-- Profile and width to order `j`, with a temporary loss of `m` powers. -/
def tailOrder (k : Kernel) (j m : ℕ) (v : Vel) : ℝ :=
  profile k v * width k v ^ j * bracket v ^ m

/-- Weight with the original logarithmic profile and width. -/
def sharpWeight (k : Kernel) (j m : ℕ) (c : ℝ) (z : Phase) : ℝ :=
  tailOrder k j m z.2 * Real.exp (-c * ‖Y z‖ ^ 2)

/-- Difference estimate with a loss of `m` powers in the velocity variable.
The upper limit on the Gaussian rate is strictly greater than 3/4. -/
def Sharp (k : Kernel) (T : ℝ) (F : Field) (j m : ℕ) : Prop :=
  ∀ c : ℝ, 1/4 ≤ c → c < (7-T)/8 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → Small l → ∀ z,
      |diff (F t) l z| ≤ C * (l.map norm).prod * sharpWeight k j m c z

/-- A common logarithmic profile bound for a family of fields. -/
def UniformSharp {ι : Type*} (k : Kernel) (T : ℝ) (F : ι → Field) (j m : ℕ) : Prop :=
  ∀ c : ℝ, 1/4 ≤ c → c < (7-T)/8 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ a, ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → Small l → ∀ z,
      |diff (F a t) l z| ≤ C * (l.map norm).prod * sharpWeight k j m c z

/-- A common bound gives the same estimate on every member of the family. -/
theorem UniformSharp.apply {ι : Type*} {k : Kernel} {T : ℝ} {F : ι → Field} {j m : ℕ}
    (h : UniformSharp k T F j m) (a : ι) : Sharp k T (F a) j m := by
  intro c hc hc'
  obtain ⟨C, hC, H⟩ := h c hc hc'
  exact ⟨C, hC, H a⟩

/-- Strict positivity of the algebraic factor. -/
theorem tailOrder_pos (k : Kernel) (j m : ℕ) (v : Vel) : 0 < tailOrder k j m v :=
  mul_pos (mul_pos (profile_pos ..) (pow_pos (radial_pos k (bracket_pos v)) _))
    (pow_pos (bracket_pos _) _)

/-- Strict positivity of the weight. -/
theorem sharpWeight_pos (k : Kernel) (j m : ℕ) (c : ℝ) (z : Phase) :
    0 < sharpWeight k j m c z :=
  mul_pos (tailOrder_pos ..) (Real.exp_pos _)

/-- The loss from replacing a bracket by a comparable bracket is polynomial. -/
theorem tailOrder_scale (k : Kernel) (j m : ℕ) {v w : Vel} {A : ℝ} (hA : 1 ≤ A)
    (h : bracket v ≤ A * bracket w) (h' : bracket w ≤ A * bracket v) :
    tailOrder k j m v ≤ A ^ (5 + 2*j + m) * tailOrder k j m w := by
  have hw : 0 < width k w := radial_pos k (bracket_pos w)
  have hv : 0 < width k v := radial_pos k (bracket_pos v)
  have hd : width k v ≤ A ^ 2 * width k w :=
    radial_scale k hA (bracket_pos v) (bracket_pos w) h
  have ha := zero_lt_one.trans_le hA
  have hb := profile_pos k w
  have hc := bracket_pos v
  refine (mul_le_mul (mul_le_mul (profile_scale k hA h') (pow_le_pow_left₀ hv.le hd j)
    (by positivity) (by positivity)) (pow_le_pow_left₀ hc.le h m) (by positivity)
    (by positivity)).trans_eq ?_
  unfold tailOrder
  simp only [mul_pow,pow_add,pow_mul]
  ring

variable {k : Kernel} {d T c c' : ℝ} {f : Gas}

/-- The cost of bounded translations with a fixed loss of Gaussian
rate is independent of the kernel. -/
theorem sharp_shift_uniform (j m : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hc : 1/4 ≤ c) (hcc : c < c') (hc' : c' ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, ∀ z s : Phase, ‖s‖ ≤ D →
      sharpWeight k j m c' (z+s) ≤ C * sharpWeight k j m c z := by
  let A := (2+D) ^ (5 + 2*j + m)
  let B := (2*D)^2 + (2*D)^2 / (c'-c)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * Real.exp B,by positivity,fun k z s hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := bracket_shift (v := z.2) ((norm_snd_le s).trans hs)
  have hb := tailOrder_scale k j m (by linarith only [hD]) h₁ h₂
  have hy : ‖Y z‖ ≤ ‖Y (z+s)‖ + 2 * D := by
    rw [Y_add]
    have h := norm_sub_le (Y z + Y s) (Y s)
    rw [add_sub_cancel_right] at h
    linarith only [h,Y_norm s,hs]
  have he : Real.exp (-c' * ‖Y (z+s)‖^2) ≤ Real.exp B * Real.exp (-c * ‖Y z‖^2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    let x := ‖Y (z+s)‖
    have hx : 0 ≤ x := norm_nonneg _
    have h₃ : 2*x*(2*D) - (c'-c)*x^2 ≤ (2*D)^2 / (c'-c) := by
      rw [le_div_iff₀ (sub_pos.mpr hcc)]
      linarith only [sq_nonneg ((c'-c)*x - 2*D)]
    have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2)
      (by linarith only [hc] : 0 ≤ c)
    have h₅ := mul_le_mul_of_nonneg_right (hcc.le.trans hc')
      (show 0 ≤ 2*x*(2*D)+(2*D)^2 by positivity)
    unfold B
    unfold x at h₃ h₅
    linarith only [h₃,h₄,h₅]
  unfold sharpWeight
  rw [mul_mul_mul_comm A]
  exact mul_le_mul hb he (Real.exp_pos _).le (mul_nonneg hA.le (tailOrder_pos ..).le)

/-- Gaussian translation with an arbitrarily small loss of rate. -/
theorem sharp_shift (k : Kernel) (j m : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hc : 1/4 ≤ c) (hcc : c < c') (hc' : c' ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z s : Phase, ‖s‖ ≤ D →
      sharpWeight k j m c' (z+s) ≤ C * sharpWeight k j m c z := by
  obtain ⟨C,hC,h⟩ := sharp_shift_uniform j m hD hc hcc hc'
  exact ⟨C,hC,h k⟩

private theorem rough_tail (k : Kernel) (j : ℕ) (z : Phase) :
    orderWeight k j z ≤ 2 ^ j * (profile k 0)⁻¹ * (1 + ‖Y z‖) ^ j *
      tailOrder k j (j+5) z.2 := by
  have h₁ : radius z ^ cost k ≤ radius z := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (radius_one z) (cost_range k).2
  have h₂ : 1 ≤ width k z.2 := by
    have hl : 1 ≤ Real.log (Real.exp 1 + bracket z.2) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        (le_add_of_nonneg_right (bracket_pos z.2).le)
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (bracket_one z.2) (by linarith only [(width_range k).1] : 0 ≤ widthExponent k))
      (Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 1/24))
  have h₃ := profile_scale k (u := 0) (v := z.2) (bracket_one z.2)
    (le_mul_of_one_le_right (bracket_pos _).le (bracket_one _))
  have h₄ : 1 ≤ (profile k 0)⁻¹ * (bracket z.2 ^ 5 * profile k z.2) := by
    rw [le_inv_mul_iff₀ (profile_pos ..),mul_one]
    exact h₃
  have hr := radius_pos z
  have hb := bracket_pos z.2
  unfold orderWeight
  refine (div_le_self (by positivity) (one_le_pow₀ (radius_one z))).trans
    ((pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) (h₁.trans (radius_le_bracket z)) j).trans ?_)
  refine (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le h₄ (one_le_pow₀ h₂ (n := j)))).trans_eq ?_
  unfold tailOrder
  simp only [mul_pow,pow_add]
  ring

/-- Upgrade a rough estimate to the exact width and profile at the cost
of finitely many powers of the bracket. The constant is uniform over
the family whenever the rough estimate is. -/
theorem uniform_sharp_seed {ι : Type*} {G : ι → Field}
    (h₀ : 0 ≤ T) (hT : T < 1) {j : ℕ} (hg : UniformGood k T G j) :
    UniformSharp k T G j (j+5) := by
  intro c _ hc'
  let a := (7+T)/8
  have h := hg a (by unfold a; linarith only [h₀])
    (by unfold a; linarith only [hT])
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨M,hM,hm⟩ := poly_exp j (sub_pos.mpr hc')
  have hp := profile_pos k 0
  refine ⟨C * 2 ^ j * (profile k 0)⁻¹ * M,by positivity,fun r t ht l hl hs z => ?_⟩
  refine (hc r t ht l hl hs z).trans ?_
  have hn := prod_nonneg l
  have hz := tailOrder_pos k j (j+5) z.2
  have he : (1 + ‖Y z‖)^j * Real.exp (-(a-t/4) * ‖Y z‖^2) ≤ M * Real.exp (-c * ‖Y z‖^2) := by
    refine (mul_le_mul_of_nonneg_right (hm _ (norm_nonneg _)) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM.le
    unfold a
    linarith only [mul_le_mul_of_nonneg_right ht.2 (sq_nonneg ‖Y z‖)]
  unfold Z sharpWeight
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (rough_tail k j z) (Real.exp_pos _).le)
    (mul_nonneg hC hn)).trans ?_
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ C * (l.map norm).prod * 2 ^ j * (profile k 0)⁻¹ * tailOrder k j (j+5) z.2)).trans_eq (by ring))

/-- A finite starting loss at each order follows from the all-orders
mixed increment estimate. -/
theorem sharp_seed (hf : IsMildFixedPoint k d f) (h₀ : 0 ≤ T) (hT : T < 1) (j : ℕ) :
    Sharp k T (moving f) j (j+5) := by
  have hg : UniformGood k T (fun _ : Unit => moving f) j := by
    intro c hc hc'
    obtain ⟨C, hC, h⟩ := good_all hf hT j c hc hc'
    exact ⟨C, hC, fun _ => h⟩
  exact (uniform_sharp_seed h₀ hT hg).apply ()

/-- The initial weight with unit Gaussian rate controls the order-j
operator norm with a constant independent of kernel and amplitude. -/
theorem sharp_datum_op_uniform (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : Phase => datum k d p.1 p.2) z‖ ≤
        C * |d| * sharpWeight k j 0 1 z := by
  obtain ⟨C,hC,h⟩ := InitialChain.datum_chain_uniform j
  refine ⟨C,hC,fun k d z => (h k d z).trans ?_⟩
  have hp := profile_pos k z.2
  have hd : 0 < width k z.2 := radial_pos k (bracket_pos z.2)
  have he : Real.exp (-((1 + width k z.2 ^ 2 / 2) * ‖z.1 + z.2‖ ^ 2)) ≤
      Real.exp (-1 * ‖Y z‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    unfold Y
    linarith only [mul_nonneg (sq_nonneg (width k z.2)) (sq_nonneg ‖z.1 + z.2‖)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by unfold sharpWeight tailOrder; ring)

/-- The sharp operator-norm estimate for the initial phase derivatives,
before absorbing any Gaussian or logarithmic factors. -/
theorem sharp_datum_op (k : Kernel) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : Phase => datum k d p.1 p.2) z‖ ≤
        C * |d| * sharpWeight k j 0 1 z := by
  obtain ⟨C,hC,h⟩ := sharp_datum_op_uniform j
  exact ⟨C,hC,h k⟩

/-- The initial mixed difference estimate is linear in the amplitude
and holds with one constant for all hard potentials. -/
theorem sharp_datum_uniform (j : ℕ) (hc : 1/4 ≤ c) (hc' : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, ∀ l : List Phase, l.length = j → Small l → ∀ z,
      |diff (fun p => datum k d p.1 p.2) l z| ≤ C * |d| * (l.map norm).prod * sharpWeight k j 0 c z := by
  obtain ⟨A,hA,ha⟩ := sharp_datum_op_uniform j
  obtain ⟨B,hB,hb⟩ := sharp_shift_uniform j 0 (Nat.cast_nonneg j) hc hc' le_rfl
  refine ⟨A * B,by positivity,fun k d l hl hh z => ?_⟩
  let F := fun p : Phase => datum k d p.1 p.2
  have hm (w : Phase) (hw : w ∈ closedBall z (l.length : ℝ)) :
      ‖iteratedFDeriv ℝ (0 + l.length) F w‖ ≤ A * |d| * (B * sharpWeight k j 0 c z) := by
    rw [zero_add,hl]
    refine (ha k d w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h₁ : ‖w-z‖ ≤ (j : ℝ) := by rwa [mem_closedBall,dist_eq_norm,hl] at hw
    simpa only [add_sub_cancel] using hb k z (w-z) h₁
  have h := mixed_mvt (datum_smooth k d) l hh z 0 hm
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

/-- Uniform finite difference version of the exact initial estimate. -/
theorem sharp_datum (k : Kernel) (d : ℝ) (j : ℕ) (hc : 1/4 ≤ c) (hc' : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : List Phase, l.length = j → Small l → ∀ z,
      |diff (fun p => datum k d p.1 p.2) l z| ≤ C * (l.map norm).prod * sharpWeight k j 0 c z := by
  obtain ⟨C,hC,h⟩ := sharp_datum_uniform j hc hc'
  exact ⟨C * |d|,by positivity,h k d⟩

end BoltzmannBlowup.Regular
