module

public import BoltzmannBlowup.Torus.Losses.Leading
public import BoltzmannBlowup.Torus.Fourier.Endpoints
public import BoltzmannBlowup.Torus.Conservation.Continuity

/-!
# The `C²` endpoint in position

For `t ∈ [0,2]` the map `x ↦ f(t,x,v)` is `C²`, an input of §4.5 from the
Hölder endpoint of §4.4 (`eq:holder`). It is continuous and periodic with
spatial Fourier coefficients `|f_k(t,v)| ≲ d_k` (`slab_xCoeff_bound`). Hence
it is the sum of its Fourier series (`endpoint_fourier_series`), which may be
differentiated twice term by term since `∑ n_k² d_k < ∞`
(`endpoint_lattice_holder`). The result is `loss_C2`.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Torus

private theorem lossC2_norm_lat_le (k : Lattice) : ‖lat k‖ ≤ nk k := by
  unfold nk bracket
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-- A continuous `ℤ³`-periodic function whose spatial Fourier coefficients satisfy
`|c_k| ≤ A d_k` is `C²`. -/
private theorem lossC2_contDiff_of_coeff (u : Vel → ℝ) (hu : Continuous u)
    (hper : ∀ x (k : Lattice), u (x + lat k) = u x) (A : ℝ)
    (hco : ∀ k, ‖xCoeff (fun x _ => u x) k 0‖ ≤ A * dk k) : ContDiff ℝ 2 u := by
  obtain ⟨hsum2, -⟩ := endpoint_lattice_holder
  have hsj : ∀ j : ℕ, j ≤ 2 → Summable (fun k : Lattice => dk k * (2 * Real.pi * nk k) ^ j) := by
    intro j hj
    refine Summable.of_nonneg_of_le (fun k => by have := dk_pos k; have := nk_pos k; positivity)
      (fun k => ?_) (hsum2.mul_left ((2 * Real.pi) ^ j))
    have h1 := one_le_nk k
    have := dk_pos k
    have h2 : nk k ^ j ≤ nk k ^ 2 := pow_le_pow_right₀ h1 hj
    calc dk k * (2 * Real.pi * nk k) ^ j = (2 * Real.pi) ^ j * (nk k ^ j * dk k) := by ring
      _ ≤ (2 * Real.pi) ^ j * (nk k ^ 2 * dk k) := by gcongr
  set c := endpointCoeff u
  have hc : ∀ k, ‖c k‖ ≤ A * dk k := hco
  have hcs : Summable fun k => ‖c k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hc ?_
    have := (hsj 0 (by norm_num)).mul_left A
    simpa using this
  set T : Lattice → Vel → ℂ := fun k x => c k * endpointChar k x
  have hT : ∀ k, T k = c k • endpointChar k := fun k => by funext x; simp [T, smul_eq_mul]
  set w : ℕ → Lattice → ℝ := fun j k => A * (dk k * (2 * Real.pi * nk k) ^ j)
  have hw : ∀ j : ℕ, (j : ℕ∞) ≤ (2 : ℕ∞) → Summable (w j) := fun j hj =>
    (hsj j (by exact_mod_cast hj)).mul_left A
  have h'f : ∀ (j : ℕ) (k : Lattice) (x : Vel), (j : ℕ∞) ≤ (2 : ℕ∞) →
      ‖iteratedFDeriv ℝ j (T k) x‖ ≤ w j k := by
    intro j k x _
    rw [hT, iteratedFDeriv_const_smul_apply ((endpointChar_contDiff k j).contDiffAt), norm_smul]
    have := nk_pos k
    have hj : ‖iteratedFDeriv ℝ j (endpointChar k) x‖ ≤ (2 * Real.pi * nk k) ^ j :=
      (endpointChar_iteratedFDeriv_le k j x).trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (lossC2_norm_lat_le k) (by positivity)) j)
    calc ‖c k‖ * ‖iteratedFDeriv ℝ j (endpointChar k) x‖
        ≤ (A * dk k) * (2 * Real.pi * nk k) ^ j :=
          mul_le_mul (hc k) hj (norm_nonneg _) ((norm_nonneg _).trans (hc k))
      _ = w j k := by simp only [w]; ring
  have hTc : ∀ k, ContDiff ℝ (2 : ℕ∞) (T k) := fun k =>
    contDiff_const.mul (endpointChar_contDiff k 2)
  have hSc : ContDiff ℝ (2 : ℕ∞) (fun x => ∑' k, T k x) := contDiff_tsum hTc hw h'f
  have hu_eq : u = Complex.reCLM ∘ (fun x => ∑' k, T k x) := by
    funext x
    simp only [Function.comp_apply, Complex.reCLM_apply, T, c]
    rw [← endpoint_fourier_series u hu hper hcs x, Complex.ofReal_re]
  rw [hu_eq]
  exact Complex.reCLM.contDiff.comp hSc

/-- The `C²` endpoint (§4.4): the slab solution is `C²` in position on
`[0,2]`. -/
theorem loss_C2 : LossGapC2 := by
  obtain ⟨ε, hε, hε₁, C, -, hC⟩ := slab_xCoeff_bound
  refine ⟨ε, hε, hε₁, fun d hd hdε t ht v => ?_⟩
  have hds : d ≤ ε₁ := hdε.trans hε₁
  obtain ⟨-, -, -, hper, -⟩ := slabSol_spec hd hds
  have hcont := slabSol_continuousOn hd hds
  have hu : Continuous (fun x => slabSol d t x v) :=
    hcont.comp_continuous (f := fun x : Vel => (t, x, v)) (by fun_prop)
      (fun x => ⟨ht, mem_univ _⟩)
  exact lossC2_contDiff_of_coeff _ hu (fun x k => hper t x v k) (C * d)
    (fun k => hC d hd hdε t ht k v)

end BoltzmannBlowup.Torus
