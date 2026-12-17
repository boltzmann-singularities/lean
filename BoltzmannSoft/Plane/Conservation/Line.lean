module

public import BoltzmannSoft.Plane.Conservation.Balance
public import BoltzmannSoft.Plane.Mild.WeightedIteration

/-!
# Moving the moment integral to free lines

In the proof of conservation in §2.2, `P_u` is constant on the free
lines of (2.1), `eq:line`. The same change of variables applies to
any nonnegative collision invariant transported by the free flow.
The time set can be the entire continuation interval for the moment
recurrence or a finite subinterval for the conservation laws.
This extends the argument to the dimension-two remark.

Main declarations `lineAccumulation_nonneg`, `lineMoment_nonneg` and `lintegral_lineMoment`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannSoft.Plane

/-- A nonnegative collision invariant which is constant along free lines. -/
structure TransportInvariant (W : Gas) : Prop where
  /-- The test function is Borel. -/
  measurable : BorelGas W
  /-- Positivity allows integration before checking moment finiteness. -/
  nonneg : ∀ t x v, 0 ≤ W t x v
  /-- The test function is transported freely. -/
  transported : ∀ t x v, W t (x + t • v) v = W 0 x v
  /-- The sum of the two particle weights is conserved at each collision. -/
  invariant : ∀ t x v w σ, ‖σ‖ = 1 →
    W t x (postV v w σ) + W t x (postW v w σ) = W t x v + W t x w

/-- The test function of §2.2, controlling positions as well as velocities. -/
theorem momentWeight_transport : TransportInvariant momentWeight where
  measurable := by unfold BorelGas momentWeight bracket; fun_prop
  nonneg := fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  transported := by intros; simp [momentWeight]
  invariant := moment_invariant

/-- Free lines parameterised by the position at time zero. -/
theorem flight_from_zero (s : ℝ) (x v : Vel) : flight 0 s x v = x + s • v := by
  simp [flight]

/-- Accumulation of a source over times in `I` on the line with initial point `z`. -/
def lineAccumulation (I : Set ℝ) (g : Gas) (z : Vel × Vel) : ℝ :=
  ∫ u in I, g u (flight 0 u z.1 z.2) z.2

/-- Weighted accumulation, evaluated in the initial coordinates. -/
def lineMoment (W : Gas) (I : Set ℝ) (g : Gas) (z : Vel × Vel) : ℝ :=
  W 0 z.1 z.2 * lineAccumulation I g z

/-- Measurability of the accumulated source in initial coordinates. -/
theorem lineAccumulation_measurable (I : Set ℝ) {g : Gas} (hg : BorelGas g) :
    Measurable (lineAccumulation I g) := by
  unfold BorelGas at hg
  have hm : Measurable (fun p : (Vel × Vel) × ℝ =>
      g p.2 (flight 0 p.2 p.1.1 p.1.2) p.1.2) := by
    exact hg.comp (show Measurable (fun p : (Vel × Vel) × ℝ =>
      (p.2, flight 0 p.2 p.1.1 p.1.2, p.1.2)) by unfold flight; fun_prop)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict I)).measurable

/-- Measurability of the weighted source in initial coordinates. -/
theorem lineMoment_measurable {W g : Gas} (hW : TransportInvariant W) (I : Set ℝ)
    (hg : BorelGas g) : Measurable (lineMoment W I g) := by
  have hm := hW.measurable
  unfold BorelGas at hm
  exact (hm.comp (show Measurable (fun z : Vel × Vel => ((0 : ℝ),z)) by fun_prop)).mul
    (lineAccumulation_measurable I hg)

/-- Nonnegativity of the integral along any line. -/
theorem lineAccumulation_nonneg (I : Set ℝ) {g : Gas} (hn : ∀ s x v, 0 ≤ g s x v)
    (z : Vel × Vel) : 0 ≤ lineAccumulation I g z :=
  integral_nonneg (fun s => hn s _ _)

/-- Nonnegativity of the weighted integral along any line. -/
theorem lineMoment_nonneg {W g : Gas} (hW : TransportInvariant W) (I : Set ℝ)
    (hn : ∀ s x v, 0 ≤ g s x v) (z : Vel × Vel) : 0 ≤ lineMoment W I g z :=
  mul_nonneg (hW.nonneg _ _ _) (lineAccumulation_nonneg I hn z)

/-- Tonelli and the free shear move a weighted phase integral of line
accumulations to the order time, space, velocity. -/
theorem lintegral_lineMoment {W g : Gas} (hW : TransportInvariant W)
    (I : Set ℝ) (hg : BorelGas g) (hn : ∀ s x v, 0 ≤ g s x v)
    (hi : ∀ x v, IntegrableOn (fun u => g u (flight 0 u x v) v) I) :
    (∫⁻ z, ENNReal.ofReal (lineMoment W I g z) ∂volume.prod volume) =
      ∫⁻ u in I, ∫⁻ x, ∫⁻ v, ENNReal.ofReal (W u x v * g u x v) := by
  let H := fun p : ℝ × Vel × Vel =>
    ENNReal.ofReal (W p.1 p.2.1 p.2.2 * g p.1 p.2.1 p.2.2)
  have hm : Measurable H := by
    have hw := hW.measurable
    unfold BorelGas at hw hg
    exact (hw.mul hg).ennreal_ofReal
  let F := fun (z : Vel × Vel) (u : ℝ) => H (u, z.1 + u • z.2, z.2)
  have hF : Measurable (Function.uncurry F) := by
    exact hm.comp (show Measurable (fun p : (Vel × Vel) × ℝ =>
      (p.2, p.1.1 + p.2 • p.1.2, p.1.2)) by fun_prop)
  have he (z : Vel × Vel) :
      ENNReal.ofReal (lineMoment W I g z) = ∫⁻ u in I, F z u := by
    rw [lineMoment, lineAccumulation, ENNReal.ofReal_mul (hW.nonneg _ _ _),
      ofReal_integral_eq_lintegral_ofReal (hi z.1 z.2) (ae_of_all _ (fun u => hn u _ _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    simp only [F, H, hW.transported, flight_from_zero, ENNReal.ofReal_mul (hW.nonneg _ _ _)]
  rw [lintegral_congr he, lintegral_lintegral_swap hF.aemeasurable]
  refine lintegral_congr fun u => ?_
  have hm' : Measurable (fun z : Vel × Vel => H (u,z)) :=
    hm.comp (show Measurable (fun z : Vel × Vel => (u,z)) by fun_prop)
  exact (lintegral_flight_shear u (fun z => H (u,z))).trans
    (lintegral_prod _ hm'.aemeasurable)

end BoltzmannSoft.Plane
