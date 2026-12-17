module

public import Landau.Exterior.Raw

/-!
# Locally uniform convergence of the hydrodynamic fields

At a nonzero position the physical trace has strictly positive mass.
The three raw moment limits therefore give joint limits of all three
normalised fields, by continuity of division at a positive denominator.
This strengthens the last assertion of §4.2, after `eq:hydro`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory

namespace Landau

/-- The hydrodynamic triple of a velocity slice. -/
def hydroFields (f : Vel → ℝ) : ℝ × Vel × ℝ := (rho f, bulk f, theta f)

namespace Exterior

/-- Convert unnormalised velocity tests to the hydrodynamic triple whenever
the terminal density is positive. The bulk velocity term in the thermal
energy depends on the slice, so it is taken outside the integral first. -/
theorem fields_of_tests {ι : Type*} {l : Filter ι}
    {g : ι → Vel → ℝ} {g₀ : Vel → ℝ}
    (hm : ∀ᶠ i in l, FiniteVelocityMoments (g i))
    (hm₀ : FiniteVelocityMoments g₀) (hρ : 0 < rho g₀)
    (hlim : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Vel → E),
      Continuous W → (∀ v, ‖W v‖ ≤ 1 + ‖v‖ ^ 2) →
      Tendsto (fun i => ∫ v, g i v • W v) l (𝓝 (∫ v, g₀ v • W v))) :
    Tendsto (fun i => hydroFields (g i)) l (𝓝 (hydroFields g₀)) := by
  have hmass : Tendsto (fun i => rho (g i)) l (𝓝 (rho g₀)) := by
    simpa only [rho, smul_eq_mul, mul_one] using hlim (fun _ => (1 : ℝ))
      continuous_const (fun v => by rw [norm_one]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hmom : Tendsto (fun i => momentum (g i)) l (𝓝 (momentum g₀)) :=
    hlim (fun v => v) continuous_id fun v => by nlinarith [sq_nonneg (‖v‖ - 1)]
  have he : Tendsto (fun i => secondMoment (g i)) l (𝓝 (secondMoment g₀)) := by
    simpa only [secondMoment, smul_eq_mul, mul_comm] using
      hlim (fun v => ‖v‖ ^ 2) (continuous_norm.pow 2) fun v => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_add_of_nonneg_left zero_le_one
  have hb : Tendsto (fun i => bulk (g i)) l (𝓝 (bulk g₀)) := (hmass.inv₀ hρ.ne').smul hmom
  refine hmass.prodMk_nhds (hb.prodMk_nhds ?_)
  rw [hm₀.theta_eq]
  exact (((hmass.const_mul 3).inv₀ (mul_ne_zero (by norm_num) hρ.ne')).mul
    ((he.sub ((hb.inner (𝕜 := ℝ) hmom).const_mul 2)).add
      ((hb.norm.pow 2).mul hmass))).congr' (hm.mono fun i hi => hi.theta_eq.symm)

end Exterior

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g) {x : Vel}

include hg

/-- The trace gives continuous hydrodynamic fields off the focus. -/
theorem exterior_fields_continuousAt (hx : x ≠ 0) :
    ContinuousAt (fun y => hydroFields (fun v => focusTrace ε g (y, v))) x := by
  refine Exterior.fields_of_tests (g := fun y v => focusTrace ε g (y, v)) ?_
    (hg.exterior_moments hx) (hg.exterior_rho_pos hx) ?_
  · exact (eventually_ne_nhds hx).mono fun _ hy => hg.exterior_moments hy
  · intro E _ _ W hW hW'
    exact (hg.exterior_test_continuousAt hx hW hW').tendsto

/-- Joint convergence as both time and position vary to a noncentral point
of the terminal slice. -/
theorem exterior_fields_joint (hx : x ≠ 0) :
    Tendsto (fun p : ℝ × Vel => hydroFields (physical ε g p.1 p.2))
      (𝓝[<] 1 ×ˢ 𝓝 x) (𝓝 (hydroFields (fun v => focusTrace ε g (x, v)))) := by
  refine Exterior.fields_of_tests (g := fun p : ℝ × Vel => physical ε g p.1 p.2) ?_
    (hg.exterior_moments hx) (hg.exterior_rho_pos hx) ?_
  · have ht : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
    exact (tendsto_fst.eventually ht).mono fun p hp => hg.physical_moments hp p.2
  · intro E _ _ W hW hW'
    exact hg.exterior_test_joint hx hW hW'

/-- The normalised fields converge locally uniformly outside the focus. -/
theorem exterior_fields :
    TendstoLocallyUniformlyOn (fun t x => hydroFields (physical ε g t x))
      (fun x => hydroFields (fun v => focusTrace ε g (x, v))) (𝓝[<] 1) {x | x ≠ 0} := by
  have ho : IsOpen {x : Vel | x ≠ 0} := isClosed_singleton.isOpen_compl
  refine ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx => ?_
  exact (((hg.exterior_fields_continuousAt hx).tendsto.comp tendsto_snd).prodMk_nhds
    (hg.exterior_fields_joint hx)).mono_right (nhds_le_uniformity _)

/-- At the origin the density diverges. -/
theorem rho_origin_atTop :
    Tendsto (fun t => rho (physical ε g t 0)) (𝓝[<] 1) atTop := by
  simpa only [smul_zero] using hg.hydrodynamics.rho_atTop hg.pos 0

/-- At the origin the temperature diverges. -/
theorem theta_origin_atTop :
    Tendsto (fun t => theta (physical ε g t 0)) (𝓝[<] 1) atTop := by
  simpa only [smul_zero] using hg.hydrodynamics.theta_atTop 0

end Controlled

end Landau
