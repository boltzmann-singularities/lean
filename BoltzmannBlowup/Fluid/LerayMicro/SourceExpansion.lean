module

public import BoltzmannBlowup.Fluid.LerayMicro.PairError

/-!
# Expansion around the two conserved factors

The source defect of Remark 4 (`sec:conclude`) contains two terms
which cancel by collision symmetry. The remaining terms contain
either a small factor times the square of the rate or the factor
estimated in `error_bound` paired with one copy of the rate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Source

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy

/-- Renormalised source on a single collision, including the moment
weight and the scaling of the conservation defect. -/
def pair (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) (p : LerayEntropy.Pair) :=
  let f := F z.1 z.2
  gamma (f p.1 / M p.1) * (QplusTerm f f p.1 p.2 - f p.1 * f p.2.1) *
    (W p.1 * cutoff ε p.1) / ε^3

/-- Quadratic rate term. -/
def dissipative (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) (p : LerayEntropy.Pair) :=
  ε * gamma (F z.1 z.2 p.1 / M p.1) * (W p.1 * cutoff ε p.1) *
    rate ε F z.1 z.2 p ^ 2

/-- Term coming from the two equilibrium factors. -/
def equilibrium (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) (p : LerayEntropy.Pair) :=
  (2/ε) * (rate ε F z.1 z.2 p * (W p.1 * sqrtM p.1 * sqrtM p.2.1))

/-- Term with one projected fluctuation. -/
def projected (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) (p : LerayEntropy.Pair) :=
  let P := Spectral.P (fluct ε F z.1 z.2)
  2 * (rate ε F z.1 z.2 p * (W p.1 * (P p.1 * sqrtM p.2.1 + sqrtM p.1 * P p.2.1)))

variable {W : Vel → ℝ} {ε : ℝ} {F : Gas} {z : ST}

/-- An expansion of the incoming product around equilibrium. -/
private theorem scalar (hε : 0 < ε) (w c a b h d u v : ℝ) :
    w*c*((a+ε*d)*(b+ε*h))/ε =
      (w*a*b)/ε + w*(u*b+a*v) +
        (((ε⁻¹ * ((c-1)*w*a) * b + (c-1)*w*u*b) +
        ((c-1)*w*a*v + c*(w*(d-1*u))*b)) +
        (c*(w*a)*(h-v) + c*(ε*w*d)*h)) := by
  field_simp
  ring

/-- The cutoff on the incoming factors can be removed at the price
of the six terms in `error`. -/
theorem incoming (hε : 0 < ε) (W : Vel → ℝ) (F : Gas) (z : ST) (p : LerayEntropy.Pair) :
    W p.1 * cutoff ε p.1 *
      (gamma (F z.1 z.2 p.1 / M p.1) * Real.sqrt (F z.1 z.2 p.1) *
        Real.sqrt (F z.1 z.2 p.2.1)) / ε =
      (W p.1 * sqrtM p.1 * sqrtM p.2.1)/ε +
      W p.1 * (Spectral.P (fluct ε F z.1 z.2) p.1 * sqrtM p.2.1 +
        sqrtM p.1 * Spectral.P (fluct ε F z.1 z.2) p.2.1) +
      error W ε F z p := by
  rw [first_identity hε,second_identity hε]
  exact scalar hε _ _ _ _ _ _ _ _

/-- Expansion of a difference of products using the rate. -/
private theorem quadratic (hε : 0 < ε) {A a b : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (g w : ℝ) :
    let r := (Real.sqrt A - Real.sqrt (a*b))/ε^2
    g * (A-a*b) * w / ε^3 = ε*g*w * r^2 + 2*r*(w*(g*Real.sqrt a*Real.sqrt b)/ε) := by
  intro r
  rw [mul_assoc g (Real.sqrt a),← Real.sqrt_mul ha]
  unfold r
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hA,Real.sq_sqrt (mul_nonneg ha hb)]
  ring

/-- The projected and equilibrium parts can be subtracted from the
single-collision source almost everywhere. -/
theorem expand (h : Leading.Fiber ε F z.1 z.2) (W : Vel → ℝ) :
    ∀ᵐ p ∂collisionVolume, pair W ε F z p =
      dissipative W ε F z p + equilibrium W ε F z p + projected W ε F z p +
        2 * (rate ε F z.1 z.2 p * error W ε F z p) := by
  have hn : ∀ᵐ v ∂(volume : Measure Vel).prod (volume : Measure Vel),
      0 ≤ F z.1 z.2 v.1 ∧ 0 ≤ F z.1 z.2 v.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h.nonneg).and
      (Measure.quasiMeasurePreserving_snd.ae h.nonneg)
  filter_upwards [before_preserving.quasiMeasurePreserving.ae hn,
    after_preserving.quasiMeasurePreserving.ae hn] with p hv hw
  have hh : 0 ≤ QplusTerm (F z.1 z.2) (F z.1 z.2) p.1 p.2 := mul_nonneg hw.1 hw.2
  have he : pair W ε F z p = dissipative W ε F z p + 2 * rate ε F z.1 z.2 p *
      (W p.1 * cutoff ε p.1 *
        (gamma (F z.1 z.2 p.1 / M p.1) * Real.sqrt (F z.1 z.2 p.1) *
          Real.sqrt (F z.1 z.2 p.2.1)) / ε) :=
    quadratic h.pos hh hv.1 hv.2 _ _
  rw [he,incoming h.pos]
  simp only [equilibrium,projected,div_eq_mul_inv]
  ring

end BoltzmannBlowup.Fluid.LerayMicro.Source
