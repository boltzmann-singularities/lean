module

public import BoltzmannSoft.Signed.TopOrder

/-!
# The recurrence for the signed phase derivatives

Section 2.4 after `eq:product` (2.8). In `signedMaximum_recurrence`,
the largest weighted physical derivative of order j in iterate n+1 is
bounded by a constant times one plus the integral of the corresponding
quantity at iterate n. The proof differentiates the signed integral equation
and uses the Leibniz bound `phase_product_bound` at each time. The lower
orders already have bounds from mixed differences, so the estimate also
applies at order zero. Theorem `signedMaximum_iterate` iterates this inequality with an explicit
exponential majorant. All constants are uniform over normalised angular
kernels with fixed soft exponent and time horizon.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace BoltzmannSoft.Regular

variable {k : Kernel} {d T t B C : ℝ} {j n : ℕ}

private theorem lower_orders (k₀ : Kernel) (hT : T < 1) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ n, ∀ t ∈ Icc 0 T,
      ∀ l : List Phase, l.length ≤ j → PaperJet k (signedField k d n) t B l := by
  choose A hA h using signed_mixed_uniform k₀ hT
  obtain ⟨B,hB⟩ := ((Set.finite_Iic j).image A).bddAbove
  have hle (i : ℕ) (hi : i ≤ j) : A i ≤ B := hB ⟨i,hi,rfl⟩
  refine ⟨B,(hA 0).trans (hle _ (Nat.zero_le _)),fun k hg hL d hd hs n t ht l hl => ?_⟩
  have hb : PaperJet k (signedField k d n) t (A l.length) l :=
    h l.length k hg hL d hd hs n t ht l rfl
  exact JetBound.mono hb (fun z => (Z_pos ..).le) (hle _ hl)

private theorem time_estimate {P W D : ℝ} {G M : ℝ → ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hi : IntegrableOn M (Icc 0 t))
    (h : ∀ u ∈ Icc 0 t, |G u| ≤ C * (D * M u + B) * P * W) :
    |∫ u in Icc 0 t, G u| ≤ C * (D * (∫ u in Icc 0 t, M u) + B) * P * W := by
  have hb : IntegrableOn (fun _ => B) (Icc 0 t) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hf := ((((hi.const_mul D).add hb).const_mul C).mul_const P).mul_const W
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hf ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs]
    exact h u hu
  · rw [integral_mul_const,integral_mul_const,integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul D) hb,integral_const_mul,setIntegral_const,
      Real.volume_real_Icc_of_le ht.1,sub_zero,smul_eq_mul]
    gcongr
    exact mul_le_of_le_one_left hB ht.2

private theorem linear_estimate {I D : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hI : 0 ≤ I) :
    B + C * (D * I + B) ≤ (B + C * B + C * D) * (1 + I) := by
  nlinarith only [mul_nonneg hC hD, mul_nonneg hB hI,
    mul_nonneg (mul_nonneg hC hB) hI]

/-- The exact recurrence of §2.4, with Mⱼⁿ defined by the spatial
and velocity coordinate derivatives and the supremum over all phase space. -/
theorem signedMaximum_recurrence (k₀ : Kernel) (hT : T < 1) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      signedMaximum k d (n+1) j t ≤ A * (1 + ∫ u in Icc 0 t, signedMaximum k d n j u) := by
  obtain ⟨B,hB,hb⟩ := lower_orders k₀ hT j
  obtain ⟨C,hC,hc⟩ := phase_product_bound k₀ j hT hB
  let D : ℝ := 12 ^ j
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨2 ^ j * (B + C * B + C * D), by positivity, fun k hg hL d hd hs n t ht => ?_⟩
  let M := signedMaximum k d n j
  let I := ∫ u in Icc 0 t, M u
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt hT⟩
  have hM (u : ℝ) (hu : u ∈ Icc 0 t) : 0 ≤ M u :=
    signedMaximum_nonneg k hd hs n j ⟨hu.1,hu.2.trans_lt ht'.2⟩
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Icc hM
  have hi : IntegrableOn M (Icc 0 t) := signedMaximum_integrable k hd hs n j ht'.1 ht'.2
  rw [mul_assoc]
  refine signedMaximum_le (by positivity) ⟨ht'.1,ht'.2.le⟩ ?_
  intro l hl z
  have hz := (Z_pos k j (1/2) z).le
  have hp := prod_nonneg l
  have hu (u : ℝ) (hu : u ∈ Icc 0 t) :
      |jet (collision k (signedField k d n)) l u z| ≤
        C * (D * M u + B) * (l.map norm).prod * Z k j (1/2) z := by
    have huT : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    exact hc k hg _ (signed_jets k hd hs hT n) u huT (D * M u)
      (mul_nonneg hD (hM u hu)) (fun a ha => hb k hg hL d hd hs n u huT a (by omega))
      (signedMaximum_controls k hd hs n j ⟨hu.1,hu.2.trans_lt ht'.2⟩) l hl z
  have hdata := hb k hg hL d hd hs 1 0 ⟨le_rfl,ht.1.trans ht.2⟩ l hl.le z
  rw [hl] at hdata
  have he := signed_jet_step k hd hs 0 (t := 0) (by norm_num) l z
  simp only [integral_Icc_eq_integral_Ioc, Ioc_self, setIntegral_empty, add_zero] at he
  rw [he] at hdata
  rw [signed_jet_step k hd hs n ht',hl]
  refine (abs_add_le ..).trans ((add_le_add hdata
    (time_estimate ⟨ht'.1,ht'.2.le⟩ hp hz hB hC hi hu)).trans ?_)
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (linear_estimate hB hC hD hI) hp) hz

/-- At the initial iteration all weighted derivatives vanish. -/
theorem signedMaximum_zero (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (j : ℕ) (ht : t ∈ Ico (0:ℝ) 1) : signedMaximum k d 0 j t = 0 := by
  refine le_antisymm ?_ (signedMaximum_nonneg k hd hs 0 j ht)
  rw [← mul_zero ((2:ℝ) ^ j)]
  refine signedMaximum_le le_rfl ⟨ht.1,ht.2.le⟩ ?_
  intro l _ z
  rw [signed_jet_zero,abs_zero,zero_mul,zero_mul]

private theorem integral_majorant (A : ℝ) (ht : 0 ≤ t) :
    (∫ u in Icc 0 t, A * Real.exp (A * u)) = Real.exp (A * t) - 1 := by
  have hc : Continuous (fun u => A * Real.exp (A * u)) := by fun_prop
  have hd : ∀ u ∈ uIcc 0 t, HasDerivAt (fun s => Real.exp (A * s)) (A * Real.exp (A * u)) u := by
    intro u _
    convert ((hasDerivAt_id' u).const_mul A).exp using 1
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable ..),
    mul_zero,Real.exp_zero]

/-- Iterating the derivative recurrence gives an exponential bound
independent of the number of Picard steps. -/
theorem signedMaximum_iterate (k₀ : Kernel) (hT : T < 1) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      signedMaximum k d n j t ≤ A * Real.exp (A * t) := by
  obtain ⟨A,hA,H⟩ := signedMaximum_recurrence k₀ hT j
  refine ⟨A,hA,fun k hg hL d hd hs n => ?_⟩
  induction n with
  | zero =>
    intro t ht
    rw [signedMaximum_zero k hd hs j ⟨ht.1,ht.2.trans_lt hT⟩]
    positivity
  | succ n ih =>
    intro t ht
    have hi := signedMaximum_integrable k hd hs n j ht.1 (ht.2.trans_lt hT)
    have hc : Continuous (fun u => A * Real.exp (A * u)) := by fun_prop
    have hI := setIntegral_mono_on hi hc.integrableOn_Icc measurableSet_Icc
      (fun u hu => ih u ⟨hu.1,hu.2.trans ht.2⟩)
    rw [integral_majorant A ht.1] at hI
    refine (H k hg hL d hd hs n t ht).trans (mul_le_mul_of_nonneg_left ?_ hA)
    linarith only [hI]

end BoltzmannSoft.Regular
