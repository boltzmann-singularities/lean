module

public import BoltzmannSoft.Signed.Moving
public import BoltzmannSoft.Signed.Limit
public import BoltzmannSoft.Regularity.Estimate

/-!
# Estimates for all signed iterates

In §2.4 following `eq:product` (2.8), the time integral controls the terms
carrying every derivative on one input. We perform the Volterra induction
on mixed forward differences and then pass to derivatives. In
`signed_differences_uniform` and `signed_mixed_uniform` the constants work
simultaneously for every iterate, every admissible amplitude and every
normalised angular kernel at fixed soft exponent and time horizon.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft.Regular

/-- The signed iteration of §2.4 in characteristic variables. -/
def signedField (k : Kernel) (d : ℝ) (n : ℕ) : Field :=
  moving (picard (signedMap k d) n)

variable {k k₀ : Kernel} {d T t : ℝ}

/-- Mixed difference version of the undamped iteration. -/
theorem signed_diff_step (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (i : ℕ) (ht : t ∈ Ico (0:ℝ) 1) (l : List Phase) (z : Phase) :
    diff (signedField k d (i+1) t) l z = diff (fun p => datum k d p.1 p.2) l z +
      ∫ u in Icc 0 t, diff (collision k (signedField k d i) u) l z := by
  have h : signedField k d (i+1) t = fun w =>
      datum k d w.1 w.2 + ∫ u in Icc 0 t, collision k (signedField k d i) u w :=
    funext (signed_moving_equation k hd hs i ht)
  rw [h,diff_add,diff_integral (F := collision k (signedField k d i))
    (signed_collision_integrable k hd hs i ht.2)]

/-- Parameters varied simultaneously in the estimates. -/
private structure Run (k₀ : Kernel) where
  k : Kernel
  hg : k.γ = k₀.γ
  hT : k.T = k₀.T
  d : ℝ
  hd : 0 < d
  hs : d ≤ SmallData.threshold k

/-- Joint family indexed by both the run and the Picard order. -/
private def family (k₀ : Kernel) (p : Run k₀ × ℕ) : Field :=
  signedField p.1.k p.1.d p.2

private theorem Run.small (a : Run k₀) : a.d ≤ SmallData.threshold k₀ := by
  simpa only [SmallData.threshold,SmallData.lineConstant,kappa,degree,a.hg,a.hT] using a.hs

private theorem Z_eq_of_gamma (hg : k.γ = k₀.γ) (j : ℕ) (c : ℝ) (z : Phase) :
    Z k j c z = Z k₀ j c z := by
  simp only [Z,orderWeight,profile,degree,radialWidth,widthExponent,hg]

private theorem family_zero (k₀ : Kernel) (T : ℝ) : UniformGood k₀ T (family k₀) 0 := by
  intro c _ hc
  have hs := SmallData.threshold_pos k₀
  refine ⟨2 * SmallData.threshold k₀,by positivity,?_⟩
  rintro ⟨a,n⟩ t _ l hl _ z
  rw [List.length_eq_zero_iff.mp hl,List.map_nil,List.prod_nil,mul_one]
  refine (signed_moving_bound a.k a.hd a.hs n t z).trans ?_
  rw [Z,orderWeight,pow_zero,mul_one]
  have hp : profile a.k z.2 = profile k₀ z.2 := by simp only [profile,degree,a.hg]
  rw [hp]
  refine mul_le_mul (mul_le_mul_of_nonneg_left a.small (by norm_num))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (profile_pos ..).le)
    (mul_nonneg (profile_pos ..).le (Real.exp_pos _).le) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hc.le (sq_nonneg ‖Y z‖)]

private theorem family_step {n : ℕ} (hT : T < 1)
    (ih : ∀ j : ℕ, j < n ∨ j = 0 → UniformGood k₀ T (family k₀) j) :
    UniformGood k₀ T (family k₀) n := by
  intro c hc hc'
  obtain ⟨A,ha,hA⟩ := datum_diff k₀ 1 n hc hc'
  obtain ⟨B,hb,hB⟩ := uniform_lower_estimate hc hc' ih
  obtain ⟨C,hc₀,hC⟩ := uniform_collision_estimate k₀ hT hc n hb
  let K := dampingRate C
  let D := 2 * (SmallData.threshold k₀ * A) + B
  have hpos := SmallData.threshold_pos k₀
  have hd : 0 ≤ D := by unfold D; positivity
  have hk : 0 ≤ K := damping_nonneg hc₀
  have he (a : Run k₀) (i : ℕ) : ∀ t ∈ Icc 0 T,
      Estimate k₀ (signedField a.k a.d i) n c 0 (D * Real.exp (K*t)) t := by
    induction i with
    | zero =>
      intro t _ l _ _ z
      have hz (l : List Phase) (z : Phase) : diff (signedField a.k a.d 0 t) l z = 0 := by
        induction l generalizing z with
        | nil => rfl
        | cons _ _ ih => simp only [diff,ih,sub_zero]
      rw [hz,abs_zero,add_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg _)) (Z_pos ..).le
    | succ i hprev =>
      intro t ht l hn hs z
      have hp := prod_nonneg l
      have h₁ (u : ℝ) (hu : u ∈ Icc 0 t) :
          |diff (collision a.k (signedField a.k a.d i) u) l z| ≤
            C * (D * Real.exp (K*u) + B) * (l.map norm).prod * Z k₀ n c z := by
        have hU : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
        have hl : Lower a.k (signedField a.k a.d i) n c B u := by
          simpa only [family,Lower,Z_eq_of_gamma a.hg] using hB (a,i) u hU
        have he' : Estimate a.k (signedField a.k a.d i) n c 0 (D * Real.exp (K*u)) u := by
          simpa only [Estimate,Z_eq_of_gamma a.hg] using hprev u hU
        have hi := signed_integrable_pair a.k a.hd a.hs i ⟨hu.1,hU.2.trans_lt hT⟩
        simpa only [signedField,add_zero,Z_eq_of_gamma a.hg] using hC a.k a.hg _ u hU.2 hi hl
          0 _ le_rfl (by positivity) he' l hn hs z
      have h₂ := damping_integral hc₀ hb hd hp ht.1 z h₁
      have h₃ : |diff (fun p => datum a.k a.d p.1 p.2) l z| ≤
          SmallData.threshold k₀ * A * Real.exp (K*t) * (l.map norm).prod * Z k₀ n c z := by
        have he' : (fun p : Phase => datum a.k a.d p.1 p.2) =
            fun p : Phase => a.d * datum k₀ 1 p.1 p.2 := by
          simp only [datum,profile,degree,width,widthExponent,a.hg,one_mul,mul_assoc]
        rw [he',diff_const_mul,abs_mul,abs_of_pos a.hd]
        refine (mul_le_mul a.small (hA l hn hs z) (abs_nonneg _) hpos.le).trans ?_
        have hu := Real.one_le_exp_iff.mpr (mul_nonneg hk ht.1)
        have hl := le_mul_of_one_le_right (mul_nonneg hpos.le ha) hu
        refine le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hp) (Z_pos ..).le)
        ring
      rw [signed_diff_step a.hd a.hs i ⟨ht.1,ht.2.trans_lt hT⟩,add_zero]
      exact (abs_add_le _ _).trans
        ((add_le_add h₃ h₂).trans_eq (by unfold D K; ring))
  refine ⟨D * Real.exp K,by positivity,?_⟩
  rintro ⟨a,i⟩ t ht l hn hs z
  have hh := he a i t ht l hn hs z
  rw [add_zero] at hh
  refine hh.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right hk (ht.2.trans hT.le))) hd) (prod_nonneg _)) (Z_pos ..).le

private theorem family_all (k₀ : Kernel) (hT : T < 1) (n : ℕ) :
    UniformGood k₀ T (family k₀) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply family_step hT
    rintro j (hj|rfl)
    · exact ih j hj
    · exact family_zero k₀ T

/-- Uniform bounds for every mixed increment of the entire signed sequence. -/
theorem signed_differences_uniform (k₀ : Kernel) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ n, ∀ t ∈ Icc 0 T, ∀ l : List Phase,
      l.length = j → Small l → ∀ z, |diff (signedField k d n t) l z| ≤
        C * (l.map norm).prod * Z k j (1/2) z := by
  obtain ⟨C,hC,h⟩ := family_all k₀ hT j (1/2) le_rfl (by norm_num)
  refine ⟨C,hC,fun k hg hL d hd hs n t ht l hl hsmall z => ?_⟩
  rw [Z_eq_of_gamma hg]
  exact h (⟨k,hg,hL,d,hd,hs⟩,n) t ht l hl hsmall z

/-- Uniform estimates for all directional phase derivatives of all signed
iterates, with the exact mixed-order weights of (2.8). -/
theorem signed_mixed_uniform (k₀ : Kernel) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ n, ∀ t ∈ Icc 0 T, ∀ l : List Phase,
      l.length = j → ∀ z, |InitialChain.mixed (signedField k d n t) l z| ≤
        C * (l.map norm).prod * Z k j (1/2) z := by
  obtain ⟨C,hC,h⟩ := uniform_mixed_bound
    (fun i => family_all k₀ hT i (1/2) le_rfl (by norm_num)) j
  refine ⟨C,hC,fun k hg hL d hd hs n t ht l hl z => ?_⟩
  rw [Z_eq_of_gamma hg]
  exact h (⟨k,hg,hL,d,hd,hs⟩,n) t ht l hl z

end BoltzmannSoft.Regular
