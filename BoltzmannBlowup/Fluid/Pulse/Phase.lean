module

public import BoltzmannBlowup.Fluid.Pulse.Rates

/-!
# Integrated norms of the phase data

For the two integrated estimates of `eq:data`, the volume in position
is bounded by a cylinder of length comparable to $rB$ and radius
comparable to $rR$. Here R is the extra slowly growing transverse
cutoff. The strict margins in the weighted exponents absorb its cost.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T t d : ℝ} {n : ℕ}

/-- A continuous quantity supported in the active region is integrable. -/
theorem active_integrable (hε : 0 < ε) {f : Phase → ℝ} (hf : Continuous f)
    (hs : ∀ x v, f (x,v) ≠ 0 → Active ε T n t x v) :
    Integrable f (volume.prod volume) := by
  let B := 4 * velScale ε n
  let A := 8 + |(T-t)/ε| * B
  apply hf.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0:Phase) (max A B)) ?_
  intro p hp
  by_contra h
  have ha := hs p.1 p.2 h
  apply hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max (ha.position hε) (ha.speed hε).2

private theorem active_integral (hε : 0 < ε) {f : Phase → ℝ}
    (hi : Integrable f (volume.prod volume)) {M : ℝ} (hf : ∀ p, ‖f p‖ ≤ M)
    (hs : ∀ x v, f (x,v) ≠ 0 → Active ε T n t x v) :
    (∫ p, f p ∂volume.prod volume) ≤
      M * (16 * Real.pi * (8 * sc n (β-1)) * (8 * sc n (γ-1))^2) *
        (16 * Real.pi * (4 * velScale ε n) * (4 * velScale ε n)^2) := by
  let G (v : Vel) := ∫ x : Vel, f (x,v)
  have hg (v : Vel) : ‖G v‖ ≤ M * (16 * Real.pi * (8 * sc n (β-1)) * (8 * sc n (γ-1))^2) := by
    unfold G
    rw [← integral_sub_right_eq_self _ (((T-t)/ε) • v)]
    have ha := sc_pos n (β-1)
    have hb := sc_pos n (γ-1)
    refine integral_tube (by positivity) (by positivity) v (fun y => hf _) ?_
    intro y hy
    have h := hs _ _ hy
    simpa only [Y, freeX, sub_add_cancel] using And.intro h.length (h.width hε)
  have hv := velScale_pos hε n
  rw [integral_prod_symm _ hi]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine integral_tube (by positivity) (by positivity) (0:Vel) hg ?_
  intro v h
  have hh : ∃ x, f (x,v) ≠ 0 := by
    by_contra! hzero
    exact h (by simp only [hzero, integral_zero])
  obtain ⟨x,hx⟩ := hh
  have hu := ((hs x v hx).speed hε).2
  exact ⟨hu, (transverse_le _ _).trans hu⟩

/-- Scale-independent factors in the phase norm estimate. -/
def phaseCost (ε j : ℝ) :=
  (1+4*ε)^j * (16 * Real.pi * 8 * 8^2) * (16 * Real.pi * (4*ε) * (4*ε)^2)

/-- Positivity of the phase norm factor. -/
theorem phaseCost_pos (hε : 0 < ε) (j : ℝ) : 0 < phaseCost ε j := by
  unfold phaseCost
  positivity

private theorem phase_algebra {C j a : ℝ} (ε : ℝ) (n : ℕ) :
    ((1+4*ε)^j * sc n ((1+κ)*j) * (C * sc n a)) *
      (16 * Real.pi * (8 * sc n (β-1)) * (8 * sc n (γ-1))^2) *
      (16 * Real.pi * (4 * velScale ε n) * (4 * velScale ε n)^2) =
    C * phaseCost ε j * sc n (a + (1+κ)*j + (β-1) + (γ-1)*2 + (1+κ)*3) := by
  unfold phaseCost velScale
  have h : sc n (a + (1+κ)*j + (β-1) + (γ-1)*2 + (1+κ)*3) =
      sc n a * sc n ((1+κ)*j) * sc n (β-1) * sc n (γ-1)^2 * sc n (1+κ)^3 := by
    rw [sc_pow, sc_pow, sc_mul, sc_mul, sc_mul, sc_mul]
    norm_num
  rw [h]
  ring

/-- A common volume estimate for the weighted mass and derivative mass. -/
theorem phase_bound (hε : 0 < ε) {f : Vel → Vel → ℝ}
    (hc : Continuous (Function.uncurry f)) (hs : ∀ x v, f x v ≠ 0 → Active ε T n t x v)
    {C a j : ℝ} (hC : 0 < C) (hj : 0 ≤ j) (hf : ∀ x v, |f x v| ≤ C * sc n a)
    (ha : a + (1+κ)*j + (β-1) + (γ-1)*2 + (1+κ)*3 ≤ -γ) :
    Integrable (phaseWeight j f) (volume.prod volume) ∧
      phaseNorm j f ≤ C * phaseCost ε j * rate n := by
  have hcont : Continuous (phaseWeight j f) :=
    ((bracket_contDiff.continuous.comp continuous_snd).rpow_const
      (fun p => Or.inl (bracket_pos p.2).ne')).mul hc.abs
  have hsup (x v : Vel) (h : phaseWeight j f (x,v) ≠ 0) : Active ε T n t x v :=
    hs x v (by intro he; exact h (by simp [phaseWeight, he]))
  have hi := active_integrable hε hcont hsup
  refine ⟨hi, ?_⟩
  have hb (p : Phase) :
      ‖phaseWeight j f p‖ ≤ (1+4*ε)^j * sc n ((1+κ)*j) * (C * sc n a) := by
    by_cases hp : phaseWeight j f p = 0
    · rw [hp, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (sc_nonneg _ _)) (mul_nonneg hC.le (sc_nonneg _ _))
    have hv := Real.rpow_le_rpow (bracket_pos _).le ((hsup p.1 p.2 hp).bracket_upper hε) hj
    rw [Real.mul_rpow (by positivity) (sc_nonneg _ _), sc_rpow] at hv
    rw [phaseWeight, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (abs_nonneg _))]
    exact mul_le_mul hv (hf _ _) (abs_nonneg _) (mul_nonneg (by positivity) (sc_nonneg _ _))
  refine (active_integral hε hi hb hsup).trans ?_
  rw [phase_algebra]
  exact mul_le_mul_of_nonneg_left (sc_le _ ha) (mul_pos hC (phaseCost_pos hε _)).le

/-- Weighted integral of a single incoming packet. -/
theorem Packets.moment_rate (S : Packets) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ t,
      Integrable (phaseWeight 2 (cell ε T S d n t)) (volume.prod volume) ∧
      phaseNorm 2 (cell ε T S d n t) ≤ C * rate n := by
  obtain ⟨C,hC,h⟩ := S.value_bound hε T hd
  refine ⟨C * phaseCost ε 2, mul_pos hC (phaseCost_pos hε _), fun n hn t =>
    phase_bound hε (hn.cell_smooth ε T d t).continuous
      (fun _ _ ha => active_of_cell ha) hC (by norm_num) (h n hn t) ?_⟩
  unfold power β γ κ
  linarith

/-- Weighted integral of the spatial derivative of a single incoming packet. -/
theorem Packets.gradient_moment_rate (S : Packets) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ i t,
      Integrable (phaseWeight (7/4) (dx (cell ε T S d n) i t)) (volume.prod volume) ∧
      phaseNorm (7/4) (dx (cell ε T S d n) i t) ≤ C * rate n := by
  obtain ⟨C,hC,h⟩ := S.dx_bound hε T hd
  refine ⟨C * phaseCost ε (7/4), mul_pos hC (phaseCost_pos hε _), fun n hn i t =>
    phase_bound hε (dx_smooth (hn.cell_smooth ε T d t) i).continuous
      (fun _ _ ha => active_of_dx ha) hC (by norm_num) (h n hn i t) ?_⟩
  unfold power β γ κ
  linarith

end BoltzmannBlowup.Fluid.Pulse
