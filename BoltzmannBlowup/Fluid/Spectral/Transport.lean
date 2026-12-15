module

public import BoltzmannBlowup.Fluid.LerayEntropy.Dynamic
public import BoltzmannBlowup.Fluid.LerayEntropy.Gram

/-!
# Macroscopic transport and stress errors

For the momentum balance of Remark 4 after `sec:conclude`,
`stressError` subtracts the collision stress and the traceless
advective tensor from the renormalised momentum flux. The two
acoustic errors `coordError` and `energyError` subtract the singular
linear parts of the fluxes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Averaging LerayEntropy LerayEntropy.Dynamic

/-- Symmetric traceless part of the momentum transport. -/
def momentumFlux (ε : ℝ) (F : Gas) (i j : Fin 3) (z : ST) :=
  transport ε F (coord j) i z - delta i j * (∑ k, transport ε F (coord k) k z) / 3

/-- Traceless quadratic tensor of the fluid velocity. -/
def advective (h : Gas) (i j : Fin 3) (z : ST) :=
  velocity h z.1 z.2 i * velocity h z.1 z.2 j - delta i j * (∑ k, velocity h z.1 z.2 k ^ 2) / 3

/-- Error in the nonlinear stress relation. -/
def stressError (ε : ℝ) (F : Gas) (i j : Fin 3) (z : ST) :=
  momentumFlux ε F i j z - stressField (rate ε F) i j z - advective (fluct ε F) i j z

/-- Momentum flux after subtracting the singular acoustic pressure. -/
def coordError (ε : ℝ) (F : Gas) (i j : Fin 3) (z : ST) :=
  transport ε F (coord j) i z - delta i j * pressure (fluct ε F) z.1 z.2 / ε

/-- Energy flux after subtracting the acoustic velocity contribution. -/
def energyError (ε : ℝ) (F : Gas) (i : Fin 3) (z : ST) :=
  transport ε F energy i z - (5/3:ℝ) * velocity (fluct ε F) z.1 z.2 i / ε

/-- A general renormalised velocity moment with the flux scaling. -/
def momentFlux (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) :=
  (∫ v, Renormalized.normalized beta F z.1 (z.2,v) * (W v * cutoff ε v)) / ε^2

/-- The first-order part of the rescaled moment. -/
def linearMoment (W : Vel → ℝ) (ε : ℝ) (H : Vel → ℝ) :=
  2 * (∫ v, H v * (sqrtM v * W v)) / ε

/-- The second-order part evaluated on the macroscopic projection. -/
def quadraticMoment (W : Vel → ℝ) (H : Vel → ℝ) :=
  ∫ v, W v * P H v ^ 2

end BoltzmannBlowup.Fluid.Spectral
