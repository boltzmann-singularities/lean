module

public import Boltzmann.Data.Moments
public import Boltzmann.Data.Analytic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passing conservation laws through the approximation

In the conservation argument for Theorem 1 (`theo:main` (i)), `eq:uniform` (4.6)
supplies an integrable majorant at each fixed time after multiplication by a
collision invariant. Pointwise convergence then passes the conserved quantities
from the regularised solutions to the limit. We also prove conservation for the
free evolution by translation in position.

The main results are `integrable_moment_of_W`, `moment_free` and
`conservation_of_tendsto`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set Topology

/-- A velocity observable bounded by the mass and kinetic energy integrand. -/
def QuadraticObservable (ψ : Vel → ℝ) : Prop :=
  Measurable ψ ∧ ∀ v, |ψ v| ≤ 1 + ‖v‖ ^ 2

/-- The mass observable. -/
theorem mass_observable : QuadraticObservable (fun _ => 1) :=
  ⟨measurable_const, fun v => by rw [abs_one]; exact le_add_of_nonneg_right (sq_nonneg _)⟩

/-- Each component of momentum is bounded by the quadratic weight. -/
theorem momentum_observable (i : Fin 3) : QuadraticObservable (fun v => v i) := by
  refine ⟨(by fun_prop), fun v => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le v i).trans (by nlinarith only [sq_nonneg (‖v‖ - 1 / 2)])

/-- The kinetic energy observable. -/
theorem energy_observable : QuadraticObservable (fun v => ‖v‖ ^ 2) :=
  ⟨(by fun_prop), fun v => by rw [abs_of_nonneg (sq_nonneg _)]; exact le_add_of_nonneg_left zero_le_one⟩

/-- Absolute integrability of the velocity moment follows from the uniform envelope. -/
theorem integrable_moment_of_W {p A t : ℝ} (hp : 5 < p) (hA : 0 ≤ A)
    (ht : t ∈ Icc (0 : ℝ) 2) {f : Gas}
    (hf : Measurable (fun z : Vel × Vel => f t z.1 z.2))
    (hW : ∀ x v, |f t x v| ≤ A * W p t x v)
    {ψ : Vel → ℝ} (hψ : QuadraticObservable ψ) :
    Integrable (fun z : Vel × Vel => ψ z.2 * f t z.1 z.2) := by
  refine (quadratic_moment_of_W hp hA ht hf hW (hψ.1.comp measurable_snd) ?_).1
  intro z
  exact (hψ.2 z.2).trans (by unfold quadraticWeight; linarith only [sq_nonneg ‖z.1‖])

/-- All moments of free transport are unchanged by translation in position. -/
theorem moment_free (p ε t : ℝ) (ψ : Vel → ℝ) :
    moment ψ (free p ε) t = moment ψ (free p ε) 0 := by
  unfold moment
  rw [← integral_flight_shear t]
  simp only [free_eq_datum p ε t, add_sub_cancel_right, datum]

/-- Sequential continuity of moments at any fixed time under the uniform bounds. -/
theorem tendsto_moment_of_W {p A t : ℝ} (hp : 5 < p) (hA : 0 ≤ A)
    (ht : t ∈ Icc (0 : ℝ) 2) {fn : ℕ → Gas} {f : Gas}
    (hm : ∀ n, Measurable (fun z : Vel × Vel => fn n t z.1 z.2))
    (hW : ∀ n x v, |fn n t x v| ≤ A * W p t x v)
    (hlim : ∀ x v, Tendsto (fun n => fn n t x v) atTop (𝓝 (f t x v)))
    {ψ : Vel → ℝ} (hψ : QuadraticObservable ψ) :
    Tendsto (fun n => moment ψ (fn n) t) atTop (𝓝 (moment ψ f t)) := by
  have hb : Integrable (fun z : Vel × Vel => |ψ z.2| * (A * W p t z.1 z.2)) := by
    refine integrable_moment_of_W hp hA ht (f := fun s x v => A * W p s x v)
      (by unfold W H Y bracket; fun_prop) (fun x v => ?_) (ψ := fun v => |ψ v|)
      ⟨by simpa only [Real.norm_eq_abs] using hψ.1.norm, fun v => (abs_abs _).trans_le (hψ.2 v)⟩
    rw [abs_of_nonneg (mul_nonneg hA (W_pos p t x v).le)]
  unfold moment
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((hψ.1.comp measurable_snd).mul (hm n)).aestronglyMeasurable) hb ?_ ?_
  · intro n
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hW n z.1 z.2) (abs_nonneg _)
  · exact Eventually.of_forall fun z => tendsto_const_nhds.mul (hlim z.1 z.2)

/-- If the regularisations preserve a quadratic observable, the limit preserves it. -/
theorem moment_conserved_of_tendsto {p A t : ℝ} (hp : 5 < p) (hA : 0 ≤ A)
    (ht : t ∈ Icc (0 : ℝ) 2) {fn : ℕ → Gas} {f : Gas}
    (hm : ∀ n t, t ∈ Icc (0 : ℝ) 2 → Measurable (fun z : Vel × Vel => fn n t z.1 z.2))
    (hW : ∀ n t, t ∈ Icc (0 : ℝ) 2 → ∀ x v, |fn n t x v| ≤ A * W p t x v)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, Tendsto (fun n => fn n t x v) atTop (𝓝 (f t x v)))
    {ψ : Vel → ℝ} (hψ : QuadraticObservable ψ)
    (hcons : ∀ n, moment ψ (fn n) t = moment ψ (fn n) 0) :
    moment ψ f t = moment ψ f 0 := by
  have h (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 2) :=
    tendsto_moment_of_W hp hA hu (fun n => hm n u hu) (fun n => hW n u hu) (hlim u hu) hψ
  exact tendsto_nhds_unique (h t ht) ((h 0 (by simp)).congr' (Eventually.of_forall
    fun n => (hcons n).symm))

/-- Passage of all three conservation laws in §5 for a common sequence of approximants. -/
theorem conservation_of_tendsto {p A t : ℝ} (hp : 5 < p) (hA : 0 ≤ A)
    (ht : t ∈ Icc (0 : ℝ) 2) {fn : ℕ → Gas} {f : Gas}
    (hm : ∀ n t, t ∈ Icc (0 : ℝ) 2 → Measurable (fun z : Vel × Vel => fn n t z.1 z.2))
    (hW : ∀ n t, t ∈ Icc (0 : ℝ) 2 → ∀ x v, |fn n t x v| ≤ A * W p t x v)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, Tendsto (fun n => fn n t x v) atTop (𝓝 (f t x v)))
    (hmass : ∀ n, moment (fun _ => 1) (fn n) t = moment (fun _ => 1) (fn n) 0)
    (hmom : ∀ n (i : Fin 3), moment (fun v => v i) (fn n) t = moment (fun v => v i) (fn n) 0)
    (hen : ∀ n, moment (fun v => ‖v‖ ^ 2) (fn n) t = moment (fun v => ‖v‖ ^ 2) (fn n) 0) :
    moment (fun _ => 1) f t = moment (fun _ => 1) f 0 ∧
    (∀ i : Fin 3, moment (fun v => v i) f t = moment (fun v => v i) f 0) ∧
    moment (fun v => ‖v‖ ^ 2) f t = moment (fun v => ‖v‖ ^ 2) f 0 :=
  ⟨moment_conserved_of_tendsto hp hA ht hm hW hlim mass_observable hmass,
    fun i => moment_conserved_of_tendsto hp hA ht hm hW hlim (momentum_observable i)
      (fun n => hmom n i),
    moment_conserved_of_tendsto hp hA ht hm hW hlim energy_observable hen⟩

end Boltzmann
