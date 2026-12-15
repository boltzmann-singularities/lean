module

public import BoltzmannBlowup.Fluid.LerayMicro.Generator

/-!
# The renormalised family satisfies the acoustic estimates

The conclusion for Remark 4 (`sec:conclude`) is the full
`LerayFlight.Acoustic` proposition. The defect primitive need not be
small on an arbitrary subinterval. Its total variation is uniformly
bounded after testing, which suffices for the acoustic argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Acoustic

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic LerayFlight MomentBalance
open Pressure (D)

/-- Time density of the absolute error after integrating in space. -/
def cost (f : ℕ → ST → ℝ) (n : ℕ) (t : ℝ) :=
  ∫ x, |f n (t,x)|

variable {U a b : ℝ} {f : ℕ → ST → ℝ}

/-- Every uniformly bounded error has a nonnegative time majorant
of uniformly bounded integral. -/
theorem time_bound (h : Uniform U f) :
    ∃ C, (∀ n t, 0 ≤ cost f n t) ∧
      (∀ n, Integrable (cost f n) (volume.restrict (Icc 0 U))) ∧
      (∀ n, (∫ t in Icc 0 U, cost f n t) ≤ C) := by
  obtain ⟨C,hc⟩ := h.bound
  exact ⟨C,fun _ _ => integral_nonneg fun _ => abs_nonneg _,
    fun n => (h.int n).abs.integral_prod_left,
    fun n => (integral_prod _ (h.int n).abs).symm.trans_le (hc n)⟩

/-- The same time majorant bounds the error accumulated on every
subinterval of the original slab. -/
theorem time_slice (h : Uniform U f) (n : ℕ) (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U) :
    |∫ z, f n z ∂interval a b| ≤ ∫ t in Icc a b, cost f n t :=
  abs_integral_le_integral_abs.trans_eq
    (integral_prod _ ((h.int n).abs.mono_measure (interval_le ha hb)))

/-- Replace both observed endpoints by the pressure and momentum pairings. -/
theorem endpoint_estimate {p q p' q' X Y δ D : ℝ}
    (hp : |p' - p| ≤ δ) (hq : |q' - q| ≤ δ)
    (he : p' - q' = X + Y) (hy : |Y| ≤ D) :
    |p - q - X| ≤ 2 * |δ| + D := by
  rw [show p-q-X = ((q'-q) - (p'-p)) + Y by linarith only [he]]
  refine (abs_add_le ..).trans (add_le_add ?_ hy)
  exact (abs_sub ..).trans ((add_le_add hq hp).trans (by linarith only [le_abs_self δ]))

end BoltzmannBlowup.Fluid.LerayMicro.Acoustic

namespace BoltzmannBlowup.Fluid.LerayEntropy

open LerayMicro.Acoustic

variable {e : ℕ → ℝ} {F : ℕ → Gas} {C : ℝ}

/-- The square-root pressure and velocity have uniformly bounded energy,
the required measurable representatives, and the static acoustic balances. -/
theorem Family.acoustic (h : Family e F C) :
    LerayFlight.Acoustic e (fun n => Dynamic.pressure (fluct (e n) (F n)))
      (fun n => velocity (fluct (e n) (F n))) := by
  obtain ⟨hp,hv,he⟩ := h.acoustic_energy
  refine ⟨h.positive,h.small,hp,hv,he,?_⟩
  intro U hU φ V hφ hw
  have hb := error_bound h hU hφ hw
  obtain ⟨δ,hδ,hd⟩ := pairing_error h hφ hw
  obtain ⟨B,hn,hi,ht⟩ := time_bound hb
  refine ⟨fun n => 2 * |δ n|,cost (fun n => error (e n) (F n) φ V),B,?_,
    fun n => by positivity,hn,hi,ht,?_⟩
  · simpa only [abs_zero,mul_zero] using hδ.abs.const_mul 2
  · intro n a ha b hb' hab
    exact endpoint_estimate (hd n b hb'.1) (hd n a ha.1)
      (observed_eq h hU hφ hw n ha hb' hab) (time_slice hb n ha hb')

end BoltzmannBlowup.Fluid.LerayEntropy
