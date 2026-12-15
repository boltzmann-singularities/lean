module

public import BoltzmannBlowup.Fluid.Pulse.Pullback

/-!
# High-order pointwise bounds on physical shells

The estimates of `eq:data` now follow by composition with the physical
pullbacks. At order m the ordinary derivatives cost $r^{-m}$, whereas
the simultaneous derivatives required in `sec:perturbation` have the
same amplitude as the undifferentiated pulse.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T t d : ℝ} {n : ℕ} {S : Packets} {x v : Vel}

/-- Exponent of the physical amplitude after m ordinary derivatives. -/
def power (d m : ℝ) := m - d - 3*(1+κ)

private theorem amplitude_factor {P C a : ℝ} (m : ℕ) (n : ℕ) :
    (velScale ε n ^ 3)⁻¹ * (C * sc n (-d) * (P * sc n a)^m) =
      ((ε^3)⁻¹ * C * P^m) * sc n (power d (a*m)) := by
  rw [velScale, mul_pow, mul_pow, sc_pow, sc_pow, mul_inv, sc_inv]
  have h : power d (a*m) = -( (1+κ) * (3:ℕ)) + -d + a*m := by unfold power; push_cast; ring
  rw [h, ← sc_mul, ← sc_mul]
  ring

private theorem derivative_pull {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P C a : ℝ} {m : ℕ} {f : E → ℝ} {g : F → ℝ} (x : E)
    (hε : 0 < ε) (hC : 0 < C) (hg : ContDiff ℝ ∞ g)
    (hb : ‖iteratedFDeriv ℝ m g 0‖ ≤ C * sc n (-d))
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ P * sc n a)
    (he : ∀ q, f (x+q) = (velScale ε n ^ 3)⁻¹ * g (L q)) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ ((ε^3)⁻¹ * C * P^m) * sc n (power d (a*m)) := by
  have hs : ContDiff ℝ ∞ (fun q => g (L q)) := hg.comp L.contDiff
  have hp := velScale_pos hε n
  have hj := jet_linear hg L 0 m
  rw [map_zero] at hj
  have ha := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) m x 0
  rw [add_zero, funext he] at ha
  rw [← ha, jet_mul_const hs (by positivity), ← amplitude_factor]
  exact mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul hb
    (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (mul_nonneg hC.le (sc_nonneg _ _))))
    (by positivity)

/-- High-order derivatives of the initial data. -/
theorem Packets.initial_bound (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ p : Phase,
      ‖iteratedFDeriv ℝ m (Function.uncurry (cell ε T S d n 0)) p‖ ≤
        C * sc n (power d m) := by
  obtain ⟨C,hC,h⟩ := S.core_jet hd m
  have hp := pullSize_pos ε T
  refine ⟨(ε^3)⁻¹ * C * pullSize ε T ^ m, by positivity, fun n hn p => ?_⟩
  let z := chart ε T n 0 p.1 p.2
  have hh := derivative_pull (f := Function.uncurry (cell ε T S d n 0))
    p hε hC (hn.translation_smooth d z) (h n hn z).1
    (initialPull ε T n) (initialPull_bound _ _ _) (fun q => by
      simp only [Function.uncurry, cell, chart_initial, z])
  rwa [one_mul] at hh

/-- High-order derivatives of simultaneous changes at the initial time. -/
theorem Packets.joint_bound (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ x v,
      ‖iteratedFDeriv ℝ m (transform ε T (cell ε T S d n) x v) 0‖ ≤
        C * sc n (power d 0) := by
  obtain ⟨C,hC,h⟩ := S.core_jet hd m
  have hp := pullSize_pos ε T
  refine ⟨(ε^3)⁻¹ * C * pullSize ε T ^ m, by positivity, fun n hn x v => ?_⟩
  let z := chart ε T n 0 x v
  have hh := derivative_pull (f := transform ε T (cell ε T S d n) x v)
    0 hε hC (hn.joint_smooth d z) (h n hn z).2
    (jointPull ε) (jointPull_bound ε T n) (fun q => by
      simp only [zero_add, transform, cell, chart_joint, z])
  rwa [zero_mul] at hh

/-- Spatial derivative estimates at arbitrary times in physical space. -/
theorem Packets.spatial_bound (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ t x v,
      ‖iteratedFDeriv ℝ m (fun y => cell ε T S d n t y v) x‖ ≤
        C * sc n (power d m) := by
  obtain ⟨C,hC,h⟩ := S.core_jet hd m
  refine ⟨(ε^3)⁻¹ * C * 1^m, by positivity, fun n hn t x v => ?_⟩
  let z := chart ε T n t x v
  have hh := derivative_pull (f := fun y => cell ε T S d n t y v)
    x hε hC (hn.translation_smooth d z) (h n hn z).1
    (spatialPull n) (spatialPull_bound _) (fun q => by
      simp only [cell, chart_spatial, z])
  rwa [one_mul] at hh

/-- Uniform amplitude estimate. -/
theorem Packets.value_bound (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ t x v,
      |cell ε T S d n t x v| ≤ C * sc n (power d 0) := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero] using
    S.spatial_bound hε T hd 0

/-- Uniform bound on each coordinate derivative. -/
theorem Packets.dx_bound (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ i t x v,
      |dx (cell ε T S d n) i t x v| ≤ C * sc n (power d 1) := by
  obtain ⟨C,hC,h⟩ := S.spatial_bound hε T hd 1
  refine ⟨C,hC,fun n hn i t x v => ?_⟩
  have hb := h n hn t x v
  rw [norm_iteratedFDeriv_one, Nat.cast_one] at hb
  unfold dx
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [axis_norm, mul_one]; exact hb)

end BoltzmannBlowup.Fluid.Pulse
