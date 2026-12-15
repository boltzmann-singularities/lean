module

public import BoltzmannBlowup.Fluid.LerayFlight.StepBound

/-!
# Square-root increments starting at an arbitrary time

After restoring the two endpoint entropy terms, the integral bound
on the clipped change controls the actual fluctuation increment.
This is the fixed-start-time estimate in Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open LerayEntropy

local notation "flow" => Renormalized.flight

variable {R ε κ W B t b C E K η : ℝ} {F : Gas}

/-- The physical fluctuation increment along a segment from t to b. -/
def increment (ε : ℝ) (F : Gas) (t b : ℝ) (z : Phase) :=
  fluct ε F b (flow ε (b-t) z).1 z.2 - fluct ε F t z.1 z.2

/-- The scalar endpoint estimate holds with one choice of clipping
threshold B for every positive Knudsen number. -/
def EndpointEstimate (κ η B : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ v a b, 0 ≤ a → 0 ≤ b →
    ((Real.sqrt b - sqrtM v) / ε - (Real.sqrt a - sqrtM v) / ε)^2 ≤
      3 * cap ε κ B v a b ^ 2 + η * ((entropyTerm v a + entropyTerm v b) / ε^2)

/-- The two entropy terms together cost at most twice the entropy
bound times the small parameter η. -/
theorem increment_estimate (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (hB : 0 < B) (hη : 0 < η) (hc : EndpointEstimate κ η B)
    (he : ∀ r ∈ Icc 0 W, entropy (F r) / ε^2 ≤ C) (R : ℝ) :
    Integrable (fun z => increment ε F t b z ^ 2) (square R) ∧
      (∫ z, increment ε F t b z ^ 2 ∂square R) ≤
        3 * stepEnergy ε κ B F t b R + 2*η*C := by
  obtain ⟨it,lt⟩ := entropy_shift h ht 0 R
  simp only [flight_zero] at it lt
  obtain ⟨ib,lb⟩ := entropy_shift h hb (b-t) R
  have isq := step_int h ht hb hB κ R
  have hu := (isq.const_mul 3).add (((it.add ib).div_const (ε^2)).const_mul η)
  have hm : Measurable (increment ε F t b) :=
    ((fluct_slice h hb).meas.comp (preserve ε (b-t)).measurable).sub (fluct_slice h ht).meas
  have hl : (fun z => increment ε F t b z ^ 2) ≤ᵐ[square R]
      (fun z => 3 * step ε κ B F t b z ^ 2 + η *
        ((entropyTerm z.2 (F t z.1 z.2) +
          entropyTerm z.2 (F b (flow ε (b-t) z).1 z.2)) / ε^2)) := by
    have hv := (preserve ε (b-t)).quasiMeasurePreserving.ae (h.nonnegative b hb)
    filter_upwards [((h.nonnegative t ht).and hv).filter_mono (ae_mono (square_le R))]
      with z hz
    exact hc ε h.knudsen _ _ _ hz.1 hz.2
  have hi : Integrable (fun z => increment ε F t b z ^ 2) (square R) := by
    refine hu.mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hl] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hz
  refine ⟨hi,(integral_mono_ae hi hu hl).trans ?_⟩
  rw [integral_add' (isq.const_mul _) (((it.add ib).div_const _).const_mul _),
    integral_const_mul,integral_const_mul,integral_div,integral_add' it ib,add_div]
  have h₁ := (div_le_div_of_nonneg_right lt (sq_nonneg ε)).trans (he t ht)
  have h₂ := (div_le_div_of_nonneg_right lb (sq_nonneg ε)).trans (he b hb)
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hη.le).trans_eq ?_)
  ring

/-- Starting at any time t, the short-flight error in square integral
is bounded by an arbitrarily small fixed term plus the production budget
integrated along the time segment. -/
theorem slice (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (htb : t ≤ b) (hs : b-t ≤ ε) (he : ε ≤ E) (hB : 0 < B) (hK : 0 < K)
    (hκ : 0 < κ) (hk : κ ≤ 1) (hR : 0 ≤ R) (hη : 0 < η)
    (hc : EndpointEstimate κ η B) (hest : ForceEstimate R κ B E K)
    (hh : ∀ r ∈ Icc 0 W, entropy (F r) / ε^2 ≤ C)
    (hu : Integrable (budget ε F C R) (volume.restrict (Icc 0 W))) :
    Integrable (fun z => increment ε F t b z ^ 2) (square R) ∧
      (∫ z, increment ε F t b z ^ 2 ∂square R) ≤
        2*η*C + (6*K/ε) * ∫ r in Icc t b, budget ε F C R r := by
  obtain ⟨hi,hl⟩ := increment_estimate h ht hb hB hη hc hh R
  have hp := step_bound h ht hb htb hs he hB hK hκ hk hR hest
    (fun r hr => (fluct_slice h hr).widen (hh r hr)) hu
  refine ⟨hi,hl.trans ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 3)) le_rfl).trans_eq
    (by ring)


end BoltzmannBlowup.Fluid.LerayFlight
