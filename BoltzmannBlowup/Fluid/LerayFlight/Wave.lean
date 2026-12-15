module

public import BoltzmannBlowup.Fluid.LerayFlight.Annulus

/-!
# Spherical acoustic test pairs

Fix the signed sound speed k, with k² = 5/3. For a scalar profile g
depending on radius r, take g′(r)/(kr) as the pressure test and
the gradient of g(r)/r as the velocity test. Translations of the
profile give outgoing waves in the argument for Remark 4
(`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {a b k r : ℝ} {g : ℝ → ℝ}

/-- Coordinate derivative of a smooth annular radial profile. The
formula with division by the radius is also valid at the centre. -/
theorem Annular.radial_D (h : Annular a b g) (x y : Vel) (i : Fin 3) :
    Pressure.D i (fun z => g ‖z-y‖) x =
      deriv g ‖x-y‖ * ((x-y) i / ‖x-y‖) := by
  change fderiv ℝ (fun z => g ‖z-y‖) x (axis i) = _
  by_cases hx : x = y
  · subst x
    have ht : Tendsto (fun z : Vel => ‖z-y‖) (𝓝 y) (𝓝 0) := by
      simpa [ContinuousAt] using
        (show Continuous (fun z : Vel => ‖z-y‖) from by fun_prop).continuousAt (x := y)
    have he : (fun z : Vel => g ‖z-y‖) =ᶠ[𝓝 y] (fun _ => 0) := h.near.comp_tendsto ht
    rw [he.fderiv_eq]
    simp
  have hn : ‖x-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have ht := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _)] at ht
  have hg := (h.smooth.differentiable (by simp) ‖x-y‖).hasDerivAt
  have hh := hg.comp_hasFDerivAt x ht
  have hinner : ⟪x-y,axis i⟫ = (x-y) i := by simp [axis,EuclideanSpace.inner_single_right]
  change fderiv ℝ (g ∘ (fun z : Vel => ‖z-y‖)) x (axis i) = _
  rw [hh.fderiv]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,innerSL_apply_apply,hinner]
  ring

/-- The radial coefficient of the vector test, before multiplication by
the coordinate relative to the centre. -/
def radialCoefficient (g : ℝ → ℝ) (r : ℝ) := deriv g r / r^2 - g r / r^3

/-- Scalar test with signed speed k. -/
def scalarWave (k : ℝ) (y : Vel) (g : ℝ → ℝ) : Potential :=
  k⁻¹ • (fun x => deriv g ‖x-y‖ / ‖x-y‖)

/-- Vector test, independent of the sign of the speed. -/
def vectorWave (y : Vel) (g : ℝ → ℝ) : Probe :=
  fun i x => radialCoefficient g ‖x-y‖ * (x-y) i

/-- The radial coefficient is supported in the original annulus. -/
theorem Annular.coefficient (h : Annular a b g) :
    Annular a b (radialCoefficient g) :=
  (h.diff.divide 2).sub (h.divide 3)

/-- The pressure test is smooth and compactly supported. -/
theorem Annular.scalar (h : Annular a b g) (k : ℝ) (y : Vel) :
    Good (scalarWave k y g) := by
  have hc : Good (fun z => deriv g ‖z-y‖ / ‖z-y‖) := by
    simpa only [pow_one] using (h.diff.divide 1).radial y
  exact ⟨hc.1.const_smul k⁻¹,hc.2.smul_left (f := fun _ => k⁻¹)⟩

private theorem coord_smooth (i : Fin 3) (y : Vel) :
    ContDiff ℝ ∞ (fun x : Vel => (x-y) i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (show ContDiff ℝ ∞ (fun x : Vel => x-y) by fun_prop)

private theorem coord_D (i : Fin 3) (x y : Vel) :
    Pressure.D i (fun z : Vel => (z-y) i) x = 1 := by
  change fderiv ℝ (fun z : Vel => (z-y) i) x (axis i) = 1
  have hd := (EuclideanSpace.proj i).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  change fderiv ℝ ((EuclideanSpace.proj i) ∘ (fun z : Vel => id z - y)) x (axis i) = _
  rw [hd.fderiv]
  change axis i i = 1
  simp [axis]

/-- The vector test is smooth and compactly supported. -/
theorem Annular.vector (h : Annular a b g) (y : Vel) (i : Fin 3) :
    Good (vectorWave y g i) :=
  ⟨(h.coefficient.radial y).1.mul (coord_smooth i y),
    (h.coefficient.radial y).2.mul_right (f' := fun x => (x-y) i)⟩

/-- Divergence of the vector test before simplifying the radial derivatives. -/
theorem Annular.divergence (h : Annular a b g) (y x : Vel) :
    divergence (vectorWave y g) x =
      deriv (radialCoefficient g) ‖x-y‖ / ‖x-y‖ * ‖x-y‖^2 +
        3 * radialCoefficient g ‖x-y‖ := by
  have hd (i : Fin 3) : Pressure.D i (vectorWave y g i) x =
      deriv (radialCoefficient g) ‖x-y‖ / ‖x-y‖ * (x-y) i ^ 2 +
        radialCoefficient g ‖x-y‖ := by
    change Pressure.D i ((fun z => radialCoefficient g ‖z-y‖) *
      (fun z : Vel => (z-y) i)) x = _
    rw [Pressure.D_mul (h.coefficient.radial y).1 (coord_smooth i y)]
    simp only [Pi.add_apply,Pi.mul_apply,h.coefficient.radial_D,coord_D]
    ring
  rw [LerayFlight.divergence,Finset.sum_apply]
  simp only [hd,Finset.sum_add_distrib,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  simp


end BoltzmannBlowup.Fluid.LerayFlight
