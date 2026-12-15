module

public import BoltzmannBlowup.Fluid.LerayFlight.Disjoint

/-!
# Dispersion of annular gradient moments

Adding the observations for the two signs of the sound speed cancels
the pressure and recovers the gradient component of the velocity.
The combined time integral vanishes for all translates of smooth
annular tests on the whole space. This is the acoustic input to
velocity compactness in Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {e : ℕ → ℝ} {p : ℕ → Scalar} {u : ℕ → Field} {U a b : ℝ}

/-- Both signs of the sound speed suffice to isolate the velocity
without any assumption about convergence of the pressure. -/
theorem observe_both (k : ℝ) (y : Vel) (P : Scalar) (V : Field) (g : ℝ → ℝ) (t : ℝ) :
    (∑ i, ∫ x, V t x i * vectorWave y g i x)^2 ≤
      observe k y P V g t ^ 2 + observe (-k) y P V g t ^ 2 := by
  have he : (∫ x, P t x * scalarWave (-k) y g x) =
      -(∫ x, P t x * scalarWave k y g x) := by
    simp only [scalarWave,Pi.smul_apply,smul_eq_mul,inv_neg,neg_mul,mul_neg,integral_neg]
  unfold observe pairing
  rw [he]
  nlinarith only [sq_nonneg (∫ x, P t x * scalarWave k y g x),
    sq_nonneg (∑ i, ∫ x, V t x i * vectorWave y g i x)]

/-- For every annular profile, the velocity observation vanishes in L²
on every bounded time interval. -/
theorem Acoustic.vector_zero (h : Acoustic e p u) (hU : 0 < U) (y : Vel)
    {g : ℝ → ℝ} (hg : Annular a b g) :
    (∀ n, Integrable (fun t => (∑ i, ∫ x, u n t x i * vectorWave y g i x)^2)
      (volume.restrict (Icc 0 U))) ∧
    Tendsto (fun n => ∫ t in Icc 0 U,
      (∑ i, ∫ x, u n t x i * vectorWave y g i x)^2) atTop (𝓝 0) := by
  have hi (n : ℕ) : Integrable (fun t => (∑ i, ∫ x, u n t x i * vectorWave y g i x)^2)
      (volume.restrict (Icc 0 U)) := by
    simpa only [observe,pairing,scalarWave,inv_zero,zero_smul,Pi.zero_apply,mul_zero,
      integral_zero,zero_add] using (h.observe_sq hU.le hg 0 y n).integrable
  let k := Real.sqrt (5/3)
  have hk : k^2 = 5/3 := Real.sq_sqrt (by norm_num)
  have hk' : (-k)^2 = 5/3 := by rw [neg_sq,hk]
  have ht := (h.wave_zero hU hg hk y).add (h.wave_zero hU hg hk' y)
  rw [zero_add] at ht
  refine ⟨hi,squeeze_zero (fun n => integral_nonneg fun t => sq_nonneg _) (fun n => ?_) ht⟩
  have i₁ := (h.observe_sq hU.le hg k y n).integrable
  have i₂ := (h.observe_sq hU.le hg (-k) y n).integrable
  unfold observation
  rw [← integral_add i₁ i₂]
  exact integral_mono (hi n) (i₁.add i₂) (fun t => observe_both k y (p n) (u n) g t)

/-- The velocity pairings with translated smooth annular gradients
converge strongly to zero in L² in time. -/
theorem Acoustic.gradient (h : Acoustic e p u) (hU : 0 < U) (y : Vel)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ha : 0 < a) (hb : a ≤ b)
    (hs : Function.support f ⊆ Icc a b) :
    (∀ n, Integrable (fun t => (∑ i, ∫ x, u n t x i * Pressure.D i (fun z => f ‖z-y‖) x)^2)
      (volume.restrict (Icc 0 U))) ∧
    Tendsto (fun n => ∫ t in Icc 0 U,
      (∑ i, ∫ x, u n t x i * Pressure.D i (fun z => f ‖z-y‖) x)^2) atTop (𝓝 0) := by
  have hg : Annular a b f := ⟨ha,hb,hf,hs⟩
  simpa only [hg.gradient_eq y] using h.vector_zero hU y hg.radius


end BoltzmannBlowup.Fluid.LerayFlight
