module

public import BoltzmannBlowup.Fluid.LerayMicro.Projection
public import BoltzmannBlowup.Fluid.LerayMicro.Tail
public import BoltzmannBlowup.Fluid.Renormalized.Young

/-!
# An integrable envelope up to a small excess

For the Leray limit in Remark 4 (`sec:conclude`), entropy handles
large square-root fluctuations in the concentrated part. The other
part is estimated using the projection onto the five modes. This
gives a continuous, integrable common velocity profile.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- Velocity profile for the high component. -/
def maxwell (τ : ℝ) (v : Vel) :=
  ((τ * Real.exp τ⁻¹ + 1) / τ) * M v

/-- Contribution of the five macroscopic modes. -/
def modes (v : Vel) := ∑ i : Fin 5, Spectral.basis i v ^ 2

/-- Combined velocity profile. -/
def profile (τ : ℝ) (v : Vel) := maxwell τ v + 2 * modes v

variable {τ ε U C : ℝ} {F : Gas}

/-- Integrability, positivity and continuity of the chosen profile. -/
theorem profile_good (hτ : 0 < τ) : Profile (profile τ) := by
  have hm : Continuous modes := continuous_finsetSum _ fun i _ =>
    (Spectral.basis_continuous i).pow 2
  have hi : Integrable modes := integrable_finsetSum _ fun i _ =>
    (Spectral.basis_memLp i).integrable_sq
  refine ⟨fun v => ?_, (continuous_const.mul continuous_M).add (continuous_const.mul hm),
    (integrable_M.const_mul _).add (hi.const_mul _)⟩
  exact add_nonneg (mul_nonneg (by positivity) (M_pos v).le)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- At a point of nonnegative density, use the convex dual estimate
with an arbitrarily small coefficient of the entropy. -/
theorem root_bound (hτ : 0 < τ) {a : ℝ} (ha : 0 ≤ a) (v : Vel) :
    (Real.sqrt a - sqrtM v)^2 ≤ τ * |entropyTerm v a| +
      (τ * Real.exp τ⁻¹ + 1) * M v := by
  have hs : (Real.sqrt a - sqrtM v)^2 ≤ a + M v := by
    linarith only [Real.sq_sqrt ha,sqrtM_sq v,
      mul_nonneg (Real.sqrt_nonneg a) (sqrtM_pos v).le]
  linarith only [hs,Renormalized.density_dom v ha hτ,
    mul_le_mul_of_nonneg_left (le_abs_self (entropyTerm v a)) hτ.le]

/-- The high component satisfies the scaled entropy estimate with a
Maxwellian remainder proportional to the local density. -/
theorem high_envelope (hε : 0 < ε) (hτ : 0 < τ) {p : ST × Vel} (hf : 0 ≤ field F p) :
    high ε τ (fluct ε F) p ≤ τ * entropyMass ε F p +
      density (fluct ε F) p.1 * maxwell τ p.2 := by
  let H := fluct ε F
  let A := (τ * Real.exp τ⁻¹ + 1) * M p.2
  have hA : 0 ≤ A := mul_nonneg (by positivity) (M_pos _).le
  have hb : field H p ^ 2 ≤ τ * entropyMass ε F p + A / ε^2 := by
    have hi := div_le_div_of_nonneg_right (root_bound hτ hf p.2) (sq_nonneg ε)
    rw [add_div,mul_div_assoc,← div_pow] at hi
    exact hi
  obtain ⟨ha,ha',he⟩ := fraction_bounds hτ ε H p.1
  refine (mul_le_mul_of_nonneg_left hb ha).trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_of_le_one_left
    (mul_nonneg hτ.le (entropyMass_nonneg ..)) ha') ?_
  refine (mul_le_mul_of_nonneg_right he (div_nonneg hA (sq_nonneg ε))).trans_eq ?_
  change ε^2 * density H p.1 / τ * (A / ε^2) = density H p.1 * maxwell τ p.2
  unfold maxwell A
  field_simp

/-- Decomposition of the full energy into the high part, low microscopic
energy and a macroscopic envelope. -/
theorem energy_split {H : Gas} (hτ : 0 < τ) (ε : ℝ) {p : ST × Vel}
    (hh : MemLp (H p.1.1 p.1.2) 2 volume) :
    field H p ^ 2 ≤ high ε τ H p + 2 * low ε τ H p +
      density H p.1 * (2 * modes p.2) := by
  let b := Spectral.P (H p.1.1 p.1.2) p.2
  have he : field H p ^ 2 ≤ 2 * field (residual H) p ^ 2 + 2 * b ^ 2 := by
    change field H p ^ 2 ≤ 2 * (field H p - b) ^ 2 + 2 * b ^ 2
    nlinarith only [sq_nonneg (field H p - 2*b)]
  have hh' : b ^ 2 ≤ density H p.1 * modes p.2 := Spectral.P_pointwise hh p.2
  obtain ⟨ha,ha',_⟩ := fraction_bounds hτ ε H p.1
  have hd := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ha')
  have hj : (1 - fraction ε τ H p.1) * b ^ 2 ≤ b ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ ha)
  unfold high low
  linarith only [hd,hj,hh']

/-- Pointwise estimate of the positive excess over the common profile. -/
theorem excess_bound (hε : 0 < ε) (hτ : 0 < τ) {p : ST × Vel} (hf : 0 ≤ field F p)
    (hh : MemLp (fluct ε F p.1.1 p.1.2) 2 volume) :
    excess (profile τ) (fluct ε F) p ≤
      2 * low ε τ (fluct ε F) p + τ * entropyMass ε F p := by
  refine max_le (add_nonneg (mul_nonneg zero_le_two (low_nonneg hτ ..))
    (mul_nonneg hτ.le (entropyMass_nonneg ..))) ?_
  have he := energy_split (p := p) hτ ε hh
  have hh' := high_envelope hε hτ hf
  unfold profile
  linarith only [he,hh']

/-- Integrated estimate for the excess. -/
theorem Data.excess_estimate (h : Data ε U C F) (hτ : 0 < τ) :
    (∫ p, excess (profile τ) (fluct ε F) p ∂full U) ≤
      2 * (∫ p, low ε τ (fluct ε F) p ∂full U) + τ * (U*C) := by
  have hw := profile_good hτ
  have hi := h.control.excess_int h.ordered hw.continuous.measurable hw.nonneg
  have hj := (h.control.low_int h.ordered hτ ε).const_mul 2
  have hk := h.entropy.1.const_mul τ
  refine (integral_mono_ae hi (hj.add hk) ?_).trans ?_
  · have hs := h.control.fibres h.ordered
    filter_upwards [h.nonnegative, Measure.quasiMeasurePreserving_fst.ae hs] with p hp hq
    exact excess_bound h.positive hτ hp hq.memLp
  · rw [integral_add' hj hk,integral_const_mul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.entropy.2 hτ.le)

end BoltzmannBlowup.Fluid.LerayMicro
