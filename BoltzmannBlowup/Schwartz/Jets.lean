module

public import BoltzmannBlowup.Schwartz.Difference
public import BoltzmannBlowup.Regularity.PhaseSmooth
public import BoltzmannBlowup.Regularity.Cascade

/-!
# Rapid decay of the phase derivatives

In Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`) the mixed bounds
in phase and velocity permit further differentiations of the equation.
We derive them by interpolation after the separate inductions for
velocity weights and phase differences. The interpolation takes a
one-dimensional step of length depending on the phase radius.
The main declarations are `Solution.jets`, `Rapid.derivative` and
`Solution.rapid_jets`.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Schwartz

open Regular

/-- A jointly continuous field with rapid phase decay uniform on
a closed time slab. -/
structure Rapid (T : ℝ) (F : Field) : Prop where
  /-- Continuity includes the endpoint at time zero. -/
  cont : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ)
  /-- All nonnegative powers of the moving phase radius are allowed. -/
  bound : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ z, |F t z| * radius z ^ m ≤ C

variable {k : Kernel} {d T : ℝ} {g : Phase → ℝ} {F G : Field}

/-- Joint continuity and existence of all phase derivatives, first
with polynomial Gaussian control, at arbitrary times. -/
theorem Solution.jets (h : Solution k d g F) (T : ℝ) : PhaseJets T F := by
  have hc := h.cont.mono
    (show Icc (0 : ℝ) T ×ˢ (univ : Set Phase) ⊆ Ici 0 ×ˢ univ from
      fun _ hp => ⟨hp.1.1,hp.2⟩)
  have hd (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j →
      Regular.Small l → ∀ z : Phase, |diff (F t) l z| ≤
        C * (l.map norm).prod * radius z ^ j * Real.exp (-(‖Y z‖ ^ 2) / 4) := by
    obtain ⟨C,hC,hb⟩ := h.differences j (1/4) le_rfl (by norm_num)
    refine ⟨C,hC,fun t ht l hl hs z => (hb t ht.1 l hl hs z).trans ?_⟩
    rw [weight,← mul_assoc,show -(1/4 : ℝ) * ‖Y z‖ ^ 2 = -(‖Y z‖ ^ 2) / 4 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((profile_le_one k _).trans (one_le_pow₀ (radius_one _)))
      (mul_nonneg hC (prod_nonneg _))) (Real.exp_pos _).le
  have hj := phase_diff_smooth hc hd
  refine ⟨fun l => ?_,fun l v t ht z => (hj l).2.1 t ht z v⟩
  obtain ⟨hc',_,C,hC,hb⟩ := hj l
  exact ⟨hc',C,hC,l.length,hb⟩

/-- The moving solution itself decays rapidly in the full phase radius. -/
theorem Solution.rapid (h : Solution k d g F) (T : ℝ) : Rapid T F := by
  refine ⟨(h.jets T).tame [] |>.cont,fun m => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.velocity m
  obtain ⟨A,hA,ha⟩ := poly_exp m (by norm_num : (0 : ℝ) < 1/4)
  refine ⟨2^m*C*A,by positivity,fun t ht z => ?_⟩
  have hv : bracket z.2 ≤ energy z := by
    unfold energy
    nlinarith only [bracket_one z.2]
  have hr : radius z ^ m ≤ 2^m * energy z^m * (A * Real.exp (1/4 * ‖Y z‖^2)) := by
    have h₁ := pow_le_pow_left₀ (radius_pos z).le (radius_le_bracket z) m
    rw [mul_pow, mul_pow] at h₁
    exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (bracket_pos _).le hv m) (by positivity))
      (ha _ (norm_nonneg _)) (by positivity) (by have := zero_le_one.trans (energy_one z); positivity))
  have hi : |F t z| * energy z^m ≤ C * Real.exp (-(1/4 : ℝ)*‖Y z‖^2) :=
    (hb t ht.1 z).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_pos _).le (profile_le_one k _)) hC)
  refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ?_
  calc
    _ = 2^m * (|F t z| * energy z^m) * (A * Real.exp (1/4 * ‖Y z‖^2)) := by ring
    _ ≤ 2^m * (C * Real.exp (-(1/4 : ℝ)*‖Y z‖^2)) * (A * Real.exp (1/4 * ‖Y z‖^2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)
    _ = _ := by
      rw [neg_mul,Real.exp_neg]
      have := Real.exp_pos (1/4 * ‖Y z‖^2)
      field_simp

private theorem Rapid.translate (h : Rapid T F) (m : ℕ) (v : Phase) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ z, ∀ s ∈ Icc (0 : ℝ) 1,
      |F t (z+s • v)| * radius z ^ m ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.bound m
  refine ⟨C*(1+3*‖v‖)^m,by positivity,fun t ht z s hs => ?_⟩
  have hv : ‖-(s • v)‖ ≤ ‖v‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hr := radius_shift hv (z+s • v)
  rw [add_neg_cancel_right] at hr
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_pos _).le hr m)
    (abs_nonneg (F t (z+s • v)))).trans ?_
  rw [mul_pow, mul_comm ((1+3*‖v‖)^m), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb t ht _) (by positivity)

/-- Rapid decay of a function and polynomial growth of its second
directional derivative imply rapid decay of its first derivative. -/
theorem Rapid.derivative {H : Field} (h : Rapid T F) (v : Phase)
    (hd : ∀ t ∈ Icc 0 T, ∀ z, HasLineDerivAt ℝ (F t) (G t z) z v)
    (hd' : ∀ t ∈ Icc 0 T, ∀ z, HasLineDerivAt ℝ (G t) (H t z) z v)
    (hg : Tame T G) (hh : Tame T H) :
    Rapid T G := by
  obtain ⟨B,hB,n,hb⟩ := hh.bound
  refine ⟨hg.cont,fun m => ?_⟩
  obtain ⟨A,hA,ha⟩ := h.translate (m+n+m) v
  refine ⟨2*A + B*(1+3*‖v‖)^n,by positivity,fun t ht z => ?_⟩
  let r := (radius z ^ (m+n))⁻¹
  have hz := radius_pos z
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (radius_one _))
  let U := fun s : ℝ => F t (z+s • v)
  let V := fun s : ℝ => G t (z+s • v)
  let W := fun s : ℝ => H t (z+s • v)
  have hU (s : ℝ) : HasDerivAt U (V s) s := phase_line_at (hd t ht _)
  have hV (s : ℝ) : HasDerivAt V (W s) s := phase_line_at (hd' t ht _)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope U V hr
    (fun u _ => (hU u).continuousAt.continuousWithinAt) (fun u _ => hU u)
  obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_slope V W hs.1
    (fun w _ => (hV w).continuousAt.continuousWithinAt) (fun w _ => hV w)
  have h₁ : |V s| * radius z ^ m ≤ 2*A := by
    rw [he, sub_zero, abs_div,abs_of_pos hr, div_eq_mul_inv,
      show r⁻¹ = radius z ^ (m+n) from inv_inv _,mul_assoc,← pow_add]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
    rw [add_mul, two_mul]
    exact add_le_add (ha t ht z r ⟨hr.le,hr'⟩) (ha t ht z 0 ⟨le_rfl,zero_le_one⟩)
  have h₂ : |W u| ≤ B * ((1+3*‖v‖)*radius z)^n := by
    have hu' : u ≤ 1 := hu.2.le.trans (hs.2.le.trans hr')
    have hv : ‖u • v‖ ≤ ‖v‖ := by
      rw [norm_smul,Real.norm_of_nonneg hu.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hu'
    have he₀ : Real.exp (-(‖Y (z+u • v)‖ ^ 2) / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg ‖Y (z+u • v)‖])
    have hp := radius_pos (z+u • v)
    exact (hb t ht _).trans ((mul_le_of_le_one_right (by positivity) he₀).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (radius_shift hv z) _) hB))
  have h₃ : |V s - V 0| * radius z ^ m ≤ B * (1+3*‖v‖)^n := by
    rw [sub_zero] at he'
    rw [← (eq_div_iff hs.1.ne').mp he', abs_mul, abs_of_pos hs.1]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul h₂ hs.2.le hs.1.le ((abs_nonneg _).trans h₂)) (by positivity)).trans_eq ?_
    unfold r
    rw [mul_pow, pow_add]
    field_simp
  have h₄ := mul_le_mul_of_nonneg_right
    (show |V 0| ≤ |V s| + |V s - V 0| by
      simpa only [sub_sub_cancel] using abs_sub (V s) (V s - V 0))
    (pow_nonneg hz.le m)
  rw [add_mul] at h₄
  simpa only [V,zero_smul,add_zero] using h₄.trans (add_le_add h₁ h₃)

/-- Every phase derivative is jointly continuous and rapidly decreasing
on the closed slab, whether or not it contains the focus. -/
theorem Solution.rapid_jets (h : Solution k d g F) (T : ℝ) (l : List Phase) :
    Rapid T (jet F l) := by
  have hj := h.jets T
  induction l with
  | nil => exact h.rapid T
  | cons v l ih =>
    exact ih.derivative v (hj.deriv l v) (hj.deriv (v::l) v)
      (hj.tame (v::l)) (hj.tame (v::v::l))

end BoltzmannBlowup.Schwartz
