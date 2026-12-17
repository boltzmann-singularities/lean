module

public import Landau.Diffusion.Quadratic

/-!
# The commutator with one derivative on the matrix

Section 2.2 (`eq:CS`). Differentiate χ²A[h] and factor out a single χ.
The remaining two terms form the diffusion matrix of one signed density,
so the weighted Cauchy–Schwarz inequality applies directly. This argument
continues to work at the boundary of the support of χ.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace Landau

/-- Addition of integrable inputs is legitimate in each matrix entry. -/
theorem diffusion_add {s : ℝ} {f g : Phase → ℝ} {q : Phase}
    (hf : Measurable f) (hg : Measurable g) (hi : HasPotential (f ∘ shift s q))
    (hj : HasPotential (g ∘ shift s q)) :
    diffusion s (fun p => f p + g p) q = diffusion s f q + diffusion s g q := by
  ext i j
  have hm := (continuous_shift s q).measurable
  simp only [diffusion, Matrix.of_apply, Matrix.add_apply, mul_add]
  exact integral_add (hi.entry (hf.comp hm) i j) (hj.entry (hg.comp hm) i j)

/-- A constant factor can be taken out of the matrix. -/
theorem diffusion_const_mul (s c : ℝ) (h : Phase → ℝ) (q : Phase) :
    diffusion s (fun p => c * h p) q = c • diffusion s h q := by
  ext i j
  simp only [diffusion, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)

/-- Closure of absolute potential integrability under scalar multiplication. -/
theorem HasPotential.const_mul {h : Vel → ℝ} (hi : HasPotential h) (c : ℝ) :
    HasPotential (fun u => c * h u) := by
  exact (Integrable.const_mul hi c).congr (.of_forall fun _ => mul_left_comm _ _ _)

/-- Closure of absolute potential integrability under addition. -/
theorem HasPotential.add {f g : Vel → ℝ} (hf : HasPotential f) (hg : HasPotential g) :
    HasPotential (fun u => f u + g u) := by
  unfold HasPotential
  simp only [mul_add]
  exact Integrable.add hf hg

namespace Diffusion

/-- Signed density remaining after differentiating χ²A and factoring out χ(q).
The values of χ and its derivative stay frozen at q. -/
def firstInput (χ : Phase → ℝ) (s : ℝ) (h : Phase → ℝ) (d : Direction) (q p : Phase) : ℝ :=
  χ q * mixed ![d] s h p + (2 * mixed ![d] s χ q) * h p

variable {s : ℝ} {h χ : Phase → ℝ}

/-- The signed input is continuous in the incoming phase point. -/
theorem firstInput_measurable (hh : ContDiff ℝ ∞ h) (d : Direction) (q : Phase) :
    Measurable (firstInput χ s h d q) :=
  ((Bernstein.mixed_smooth ![d] s hh).continuous.measurable.const_mul _).add
    (hh.continuous.measurable.const_mul _)

/-- Differentiating the matrix through χ² at the fixed point q. -/
theorem mixed_cutMatrix_single (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ k : ℕ, ∃ A : ℝ, NormBound k s A h) (hχ : ContDiff ℝ ∞ χ)
    (q : Phase) (d : Direction) (i j : Fin 3) :
    mixed ![d] s (fun p => cutMatrix χ s h p i j) q =
      χ q * diffusion s (firstInput χ s h d q) q i j := by
  obtain ⟨A, hA⟩ := hb 1
  have hd := (diffusion_smooth hs hh hb i j).differentiable (by simp) q
  have hc := hχ.differentiable (by simp) q
  have hf := hasPotential_mixed hs hh hA le_rfl ![d] q
  have hg := hA.hasPotential hs.1 hh.continuous.measurable q
  have hmix : mixed ![d] s (fun p => diffusion s h p i j) q =
      diffusion s (mixed ![d] s h) q i j := mixed_diffusion hs hh hb _ _ _ _
  unfold firstInput
  rw [diffusion_add (f := fun p => χ q * mixed ![d] s h p)
    (g := fun p => 2 * mixed ![d] s χ q * h p)
    ((Bernstein.mixed_smooth ![d] s hh).continuous.measurable.const_mul _)
    (hh.continuous.measurable.const_mul _) (hf.const_mul _) (hg.const_mul _),
    diffusion_const_mul, diffusion_const_mul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← hmix]
  simp only [cutMatrix, Matrix.smul_apply, smul_eq_mul, Bernstein.mixed_single,
    Bernstein.directional]
  rw [fderiv_fun_mul (c := fun p => χ p ^ 2) (hc.pow 2) hd, fderiv_fun_pow 2 hc]
  simp only [add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by rfl, pow_one]
  ring

/-- Uniform bound on the signed input, with the same number of W derivatives. -/
theorem firstInput_le {A N : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ A) (hn : NormBound 1 s N h)
    (d : Direction) (q : Phase) (hc : |χ q| ≤ 1) (hd : |mixed ![d] s χ q| ≤ A) (p : Phase) :
    |firstInput χ s h d q p| ≤ (1 + 2 * A) * (1 + N) * weight (wCount ![d]) s p.1 p.2 := by
  have hN := hn.nonneg
  have hw := (weight_pos (wCount ![d]) hs p.1 p.2).le
  have hP : P p.1 p.2 ≤ weight (wCount ![d]) s p.1 p.2 :=
    le_mul_of_one_le_right (P_pos _ _).le (one_le_pow₀ (one_le_lam hs _ _))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (add_le_add (mul_le_mul hc (hn le_rfl ![d] p) (abs_nonneg _) zero_le_one)
    (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
      ((hn.zero p).trans (mul_le_mul_of_nonneg_left hP hN)) (abs_nonneg _) (by positivity))).trans ?_
  nlinarith only [hw, mul_nonneg ha hw]

end Diffusion

/-- Estimate (`eq:CS`) for the actual differentiated cut-off matrix in (3.3).
It is uniform in every positive approximation index. -/
theorem cut_coefficient_cs :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ {s N : ℝ} {h : Phase → ℝ},
      s ∈ Ioc (0 : ℝ) 1 → 0 ≤ N → ContDiff ℝ ∞ h → (∀ k : ℕ, ∃ A : ℝ, NormBound k s A h) →
      NormBound 1 s N h → (∀ p : Phase, P p.1 p.2 / 2 ≤ h p) →
      ∀ (q : Phase) (d : Direction) (j : Fin 3) (ξ : Vel),
        |∑ i, mixed ![d] s (fun p => cutMatrix (cutoff n) s h p i j) q * ξ i| * lam s q.1 q.2 ≤
        C * (1 + N) * Real.sqrt (form (cutMatrix (cutoff n) s h q) ξ ξ) *
          Real.sqrt (Lambda s) * lam s q.1 q.2 ^ wCount ![d] := by
  obtain ⟨A, ha, hcut⟩ := cutoff_mixed_bound 1
  let C := Real.sqrt (2 * kernelConstant) * (1 + 2 * A)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro n hn s N h hs hN hh hb h1 hp q d j ξ
  let χ := cutoff n
  have hc : |χ q| ≤ 1 := (abs_of_nonneg (cutoff_mem n q).1).trans_le (cutoff_mem n q).2
  have hd := (hcut n hn le_rfl ![d] s ⟨hs.1.le, hs.2⟩ q).1
  have ha' := zero_le_one.trans ha
  have hχ := cutoff_smooth n
  have hi := h1.hasPotential hs.1 hh.continuous.measurable q
  have hd' := hasPotential_mixed hs hh h1 le_rfl ![d] q
  have hfi : HasPotential (Diffusion.firstInput χ s h d q ∘ shift s q) :=
    (hd'.const_mul (χ q)).add (hi.const_mul (2 * mixed ![d] s χ q))
  have hb' := diffusion_cs hs
    (show 0 ≤ (1 + 2 * A) * (1 + N) by positivity) (Bernstein.wCount_le ![d])
    hh.continuous.measurable (Diffusion.firstInput_measurable hh d q) hi hfi hp
    (Diffusion.firstInput_le hs.1.le ha' h1 d q hc hd) ξ j
  simp only [Diffusion.mixed_cutMatrix_single hs hh hb hχ q d, mul_assoc (cutoff n q),
    ← Finset.mul_sum, ← form_basisVec, abs_mul]
  simp only [cutMatrix, form_smul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hl := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb' (abs_nonneg _)).trans ?_
  calc
    _ = C * (1 + N) * (|cutoff n q| * Real.sqrt (form (diffusion s h q) ξ ξ)) *
        Real.sqrt (Lambda s) * lam s q.1 q.2 ^ wCount ![d] := by
      unfold C
      ring
    _ ≤ _ := by
      gcongr
      exact le_max_right _ _

end Landau
