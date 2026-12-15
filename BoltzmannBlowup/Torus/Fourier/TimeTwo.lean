module

public import BoltzmannBlowup.Torus.Fourier.Estimates
public import BoltzmannBlowup.Torus.Global.Continuation

/-!
# The Fourier bound at time two (`eq:four`, input of §5, `sec:global`)

The weighted supremum bound of (4.3) at `t = 2` for the slab solutions,
uniformly in the amplitude, in the form `FourierUniform` used by §5
(`Torus/Global/Continuation.lean`). The phase Fourier transform `fourierSlice` over
`𝕋³ × ℝ³` agrees with the iterated transform `phi` by Fubini
(`fourierSlice_eq_phi`), and `bk = bB` (`bk_eq_bB`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The sequence `b_k` of (4.2) is `B(lat k)`. -/
theorem bk_eq_bB (k : Lattice) : bk k = bB k := by
  have hn := nk_pos k
  have hL := Lk_pos k
  have hdeg : degree κ = 3 := by simp [degree, κ, Kernel.constant]
  rw [bk, bB, B, profile, hdeg, Real.rpow_neg hn.le, Real.rpow_neg hL.le]
  simp only [nk, Lk]
  rw [one_div, mul_inv]

/-- The phase Fourier transform agrees with the iterated one on slices bounded
by the weight. -/
theorem fourierSlice_eq_phi {A t : ℝ} {f : Vel → Vel → ℝ} (hf : SliceBound A t f)
    (k : Lattice) (η : Vel) : fourierSlice f k η = phi f k η := by
  set F : Vel × Vel → ℂ := fun z =>
    Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ + ⟪η, z.2⟫ : ℝ) : ℂ)) * Complex.I) *
      (f z.1 z.2 : ℂ) with hF
  have hFm : Measurable F := by
    refine Measurable.mul ?_ (Complex.measurable_ofReal.comp hf.measurable)
    exact Complex.measurable_exp.comp (by fun_prop)
  have hnorm : ∀ z, ‖F z‖ = |f z.1 z.2| := fun z => by
    rw [hF, norm_mul, norm_cexp_neg_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hWi := W_cell_integrable t
  have hint : Integrable F phase := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun v => ?_
      refine Integrable.mono' ((hWi.1 v).const_mul A) ?_ (Eventually.of_forall fun x => ?_)
      · exact (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · rw [hnorm]; exact hf.bound x v
    · refine Integrable.mono' (hWi.2.const_mul A) ?_ (Eventually.of_forall fun v => ?_)
      · have h2 : Measurable (fun p : Vel × Vel => ‖F (p.2, p.1)‖) :=
          (hFm.comp measurable_swap).norm
        exact (h2.stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict cell)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _),
          ← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
          ((hWi.1 v).const_mul A) (Eventually.of_forall fun x => ?_)
        show ‖F (x, v)‖ ≤ A * W t x v
        rw [hnorm]; exact hf.bound x v
  unfold fourierSlice
  rw [integral_prod_symm F hint]
  unfold phi xCoeff
  congr 1
  funext v
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [hF]
  push_cast
  rw [show -(2 * (Real.pi : ℂ) * (⟪lat k, x⟫ : ℂ) + (⟪η, v⟫ : ℂ)) * Complex.I =
      -(⟪η, v⟫ : ℂ) * Complex.I + -(2 * (Real.pi : ℂ) * (⟪lat k, x⟫ : ℂ)) * Complex.I by ring,
    Complex.exp_add]
  ring

/-- The weighted supremum bound of (4.3) at time two, uniformly in small
amplitudes, as required by §5. -/
theorem fourier_uniform : FourierUniform := by
  obtain ⟨ε, hε, hε₁, M, hM, hF⟩ := slab_fourierBounds
  refine ⟨M, ε, hε, fun d hd => ?_⟩
  obtain ⟨hd0, hdε⟩ := hd
  obtain ⟨Ψ, hΨ, hdom⟩ := hF d hd0 hdε
  obtain ⟨hb, -, -, hper, hbd⟩ := slabSol_spec hd0 (hdε.trans hε₁)
  have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hsl : SliceBound (2 * d) 2 (slabSol d 2) :=
    ⟨hb.comp (measurable_const.prodMk measurable_id), fun x v => by
      rw [abs_of_nonneg (hbd 2 h2 x v).1]; exact (hbd 2 h2 x v).2.1⟩
  intro k η
  set ζ := η - (τ 2 * (2 * Real.pi)) • lat k with hζ
  have hζ' : ζ + τ 2 • Kf k = η := by
    rw [hζ, Kf, smul_smul]; abel
  have hb0 := bk_pos k
  have hz := bracket_rpow_neg_six_pos ζ
  -- the bound on the scaled coefficient
  have h1 : ‖phi (slabSol d 2) k η‖ ≤ d * (M * bk k * bracket ζ ^ (-6 : ℝ)) := by
    have := (hdom k 2 h2 ζ).trans (hΨ.sup k ζ)
    rw [hζ', coef, show scale d⁻¹ (slabSol d) 2 = fun x v => d⁻¹ * slabSol d 2 x v from rfl,
      phi_const_mul, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd0.le)] at this
    rw [inv_mul_le_iff₀ hd0] at this
    exact this
  have h6 : bracket ζ ^ 6 * bracket ζ ^ (-6 : ℝ) = 1 := by
    rw [Real.rpow_neg (bracket_pos ζ).le, show ((6 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_inv_cancel₀ (by have := bracket_pos ζ; positivity)]
  rw [fourierSlice_eq_phi hsl, ← bk_eq_bB]
  calc bracket ζ ^ 6 * ‖phi (slabSol d 2) k η‖
      ≤ bracket ζ ^ 6 * (d * (M * bk k * bracket ζ ^ (-6 : ℝ))) := by
        gcongr
    _ = M * d * bk k * (bracket ζ ^ 6 * bracket ζ ^ (-6 : ℝ)) := by ring
    _ = M * d * bk k := by rw [h6, mul_one]

end BoltzmannBlowup.Torus
