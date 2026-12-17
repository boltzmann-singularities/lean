module

public import BoltzmannSoft.Data.DerivativeNorm
public import BoltzmannSoft.Data.Fourier
public import BoltzmannSoft.Data.Velocity
public import BoltzmannSoft.Phase.Shear

/-!
# Full phase-space Sobolev regularity of the initial datum

For Theorem 1 (`theo:main`, §1.2) we prove H^s* membership of the
datum (1.2), `eq:datum`, directly by Fourier estimates. Its velocity
derivatives at fixed y = x + v are integrable and square-integrable
jointly in (y,v), hence also in v for almost every y.
In `sheared_velocity_sobolev`, four derivatives suffice for all
soft exponents. Combining this with the spatial Gaussian estimate and
undoing the shear gives `datum_phase_sobolev`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped FourierTransform ContDiff

namespace BoltzmannSoft

/-- A partial Sobolev estimate in velocity from bounds on the physical derivatives. -/
theorem velocity_sobolev_of_derivatives {g : Vel → Vel → ℝ} {n : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hsn : s ≤ n)
    (hm : Measurable (fun z : Vel × Vel => g z.1 z.2)) (hc : ∀ y, ContDiff ℝ ∞ (g y))
    (hi : ∀ j : ℕ, j ≤ n →
      Integrable (fun z : Vel × Vel => ‖iteratedFDeriv ℝ j (g z.1) z.2‖) (volume.prod volume))
    (h₂ : Integrable (fun z : Vel × Vel => ‖g z.1 z.2‖ ^ 2) (volume.prod volume))
    (hn : Integrable (fun z : Vel × Vel => ‖iteratedFDeriv ℝ n (g z.1) z.2‖ ^ 2)
      (volume.prod volume)) :
    Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s *
      ‖spatialTransform ((fun p : Vel × Vel => (g p.1 p.2 : ℂ)) ∘ Prod.swap) z‖ ^ 2)
      (volume.prod volume) := by
  let G := fun p : Vel × Vel => (g p.1 p.2 : ℂ)
  let H := fun z : Vel × Vel => (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform (G ∘ Prod.swap) z‖ ^ 2
  let m : ℝ := Module.finrank ℝ Vel
  have hG : Measurable G := hm.complex_ofReal
  have hT := spatialTransform_measurable (hG.comp measurable_swap)
  have hH : Measurable H := by unfold H; fun_prop
  have hpos (z) : 0 ≤ H z := by unfold H; positivity
  have hall : ∀ᵐ y ∂(volume : Measure Vel), ∀ j : ℕ, j ≤ n →
      Integrable (fun v => ‖iteratedFDeriv ℝ j (g y) v‖) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => (hi j hj).prod_right_ae
  have hslice : ∀ᵐ y ∂(volume : Measure Vel), Integrable (fun ξ => H (ξ, y)) ∧
      (∫ ξ, H (ξ, y)) ≤ (1 + m) ^ n * ((∫ v, ‖g y v‖ ^ 2) +
        m * ∫ v, ‖iteratedFDeriv ℝ n (g y) v‖ ^ 2) := by
    filter_upwards [hall, h₂.prod_right_ae, hn.prod_right_ae] with y h₁y h₂y hny
    have h := derivative_sobolev_bound (E := Vel) (f := g y) (n := n) hs hsn
      (hc y) h₁y h₂y hny
    simpa only [H, G, m, spatialTransform, Function.comp_apply, Prod.swap_prod_mk] using h
  refine (integrable_prod_iff' hH.aestronglyMeasurable).2
    ⟨hslice.mono fun _ h => h.1, ?_⟩
  have hmajor := (h₂.integral_prod_left.add (hn.integral_prod_left.const_mul m)).const_mul
    ((1 + m) ^ n)
  refine hmajor.mono' (hH.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
  filter_upwards [hslice] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_of_nonneg (hpos _)]
  exact hy.2

open InitialChain

private theorem sheared_measurable (k : Kernel) (d : ℝ) :
    Measurable (fun z : Vel × Vel => sheared k d z.1 z.2) :=
  (datum_smooth k d).continuous.measurable.comp
    (show Measurable (fun z : Vel × Vel => (z.1 - z.2, z.2)) by fun_prop)

private theorem sheared_sq_integrable (k : Kernel) (d : ℝ) :
    Integrable (fun z : Vel × Vel => ‖sheared k d z.1 z.2‖ ^ 2) (volume.prod volume) := by
  simpa only [norm_iteratedFDeriv_zero] using velocity_derivative_integrable k d 0

/-- The velocity part of the Sobolev estimate at fixed y = x + v, §1.2. -/
theorem sheared_velocity_sobolev (k : Kernel) (d : ℝ) :
    Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ sobolevIndex k *
      ‖spatialTransform ((fun p : Vel × Vel => (sheared k d p.1 p.2 : ℂ)) ∘ Prod.swap) z‖ ^ 2)
      (volume.prod volume) := by
  have hs := sobolev_index_bounds k
  refine velocity_sobolev_of_derivatives (g := sheared k d) (n := 4) (by linarith)
    (by norm_num; linarith only [hs.2]) (sheared_measurable k d) ?_ (fun j _ => velocity_derivative_L1 k d j)
    (sheared_sq_integrable k d) (velocity_derivative_integrable k d 4)
  intro y
  have idv : ContDiff ℝ ∞ (fun v : Vel => v) := contDiff_id
  have h := (datum_smooth k d).comp (((contDiff_const (c := y)).sub idv).prodMk idv)
  change ContDiff ℝ ∞ (fun v => sheared k d y v)
  simpa only [Function.comp_def, sheared] using h

private theorem phaseShear_eq {E : Type*} (g : Vel × Vel → E) :
    phaseShear g = fun z => g (z.1 + z.2, z.2) := rfl

/-- Theorem 1, initial Hˢ membership on the full six-dimensional phase space.
This holds for all amplitudes, with s exactly the exponent of the paper. -/
theorem datum_phase_sobolev (k : Kernel) (d : ℝ) :
    IntegrablePhaseSobolev (sobolevIndex k) (fun z => datum k d z.1 z.2) := by
  let g := fun z : Vel × Vel => sheared k d z.1 z.2
  have hg : Integrable g (volume.prod volume) := by
    apply (integrable_norm_iff (sheared_measurable k d).aestronglyMeasurable).mp
    simpa only [norm_iteratedFDeriv_zero] using velocity_derivative_L1 k d 0
  have hi := phase_shear_integrable hg
  have h₂ := phase_shear_integrable (sheared_sq_integrable k d)
  simp only [phaseShear_eq, g, sheared, add_sub_cancel_right] at hi h₂
  refine ⟨hi, (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr h₂, ?_⟩
  have hs : 0 ≤ sobolevIndex k := by linarith [(sobolev_index_bounds k).1]
  have h := phase_shear_sobolev (sheared_measurable k d).complex_ofReal hg.ofReal hs
    (sheared_spatial_sobolev k d) (sheared_velocity_sobolev k d)
  simpa only [phaseShear_eq, sheared, add_sub_cancel_right] using h

end BoltzmannSoft
