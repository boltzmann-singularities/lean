module

public import BoltzmannBlowup.Fluid.GaussianPulse.Preparation.Tail
public import BoltzmannBlowup.Fluid.GaussianPulse.Preparation.Initial
public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Main

/-!
# Smooth preparation of the compensated Gaussian datum

For (3.4) and (5.1), `eq:pulse` and `eq:datum`, the finite Gaussian
approximations are rapidly decreasing in velocity. They need no spatial
cutoff. The result `prepared_of_rapid` uses just the exterior Maxwellian
identity and rapid velocity decay for the regular summand. Then `prepared`
specialises to the given family of backgrounds and `compensated` to the
coefficient in (5.1).
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse BoltzmannBlowup.Fluid.Classical

variable {ε T T' d δ a : ℝ} {u : Field} {A : ℝ → Gas} {S : Packets}

private theorem regular_motion {G : Gas} (hG : Rapid (Function.uncurry (G 0)))
    (hs : ∃ R : ℝ, 0 < R ∧ ∀ x v, R ≤ ‖x‖ → G 0 x v = M v)
    (ε T : ℝ) (m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Motion, b.Tame m D → ∀ x v,
      ‖iteratedFDeriv ℝ m (transform ε T G x v ∘ b.coordinates) 0‖ ≤
        C * weight ε T 0 x v := by
  obtain ⟨R,hR,hr⟩ := hs
  have hj (i : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ _ : ℕ, ∀ x v,
        ‖iteratedFDeriv ℝ i (transform ε T G x v) 0‖ ≤ C * weight ε T 0 x v := by
    obtain ⟨C,hC,hc⟩ := hG.joint hR hr ε T i
    exact ⟨C,hC,fun _ => hc⟩
  obtain ⟨C,hC,hc⟩ := motion_bound_of_joint (g := fun _ => G)
    (ε := ε) (T := T) (W := weight ε T 0) (fun x v => (weight_pos ε T 0 x v).le)
    (fun _ => hG.smooth) hj m hD
  exact ⟨C,hC,hc 0⟩

/-- A single lower cutoff works for every regular summand, every positive
coefficient and every field with the given initial trace. -/
theorem prepared_of_rapid (S : Packets) (hε : 0 < ε) (hT : 0 < T)
    (hd : d ∈ Icc (-(1:ℝ)/256) (1/128)) :
    ∀ᶠ N in atTop, ∀ {G : Gas}, Rapid (Function.uncurry (G 0)) →
      (∃ R : ℝ, 0 < R ∧ ∀ x v, R ≤ ‖x‖ → G 0 x v = M v) →
      ∀ c > (0:ℝ), ∀ {F : Gas},
      (∀ x v, F 0 x v = G 0 x v + c * series ε T S d N 0 x v) →
      Classical.Data ε T F (fun j => G + c • segment ε T S d N j) := by
  filter_upwards [eventually_initial_bounds S hε hT,segment_joint S hε T hd.1 hd.2]
    with N hi hj G hG hs c hc F hF
  have h := hi d hd
  refine ⟨fun j => hG.combine (h.rapid j) hc.le,?_,?_,?_⟩
  · intro η hη
    filter_upwards [segment_approx S hε hT N hd (show 0 < η/c by positivity)]
      with j hJ x v
    change |G 0 x v + c * segment ε T S d N j 0 x v - F 0 x v| ≤ _
    rw [hF,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left (hJ x v) hc.le).trans ?_
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']
    exact mul_le_mul_of_nonneg_left (Gain.narrow_le_envelope ..) hη.le
  · intro m
    obtain ⟨A,hA,ha⟩ := hG.ordinary ε T m
    obtain ⟨B,hB,hb⟩ := h.ordinary m
    refine ⟨A+c*B,by positivity,fun j x v => ?_⟩
    exact (sum_derivative hG.smooth (h.rapid j).smooth hc.le (x,v) m).trans
      (combine_bound hc.le hB (pow_nonneg (bracket_pos _).le _) (ha x v) (hb j x v))
  · intro m D hD
    obtain ⟨A,hA,ha⟩ := regular_motion hG hs ε T m hD
    obtain ⟨B,hB,hb⟩ := hj m hD
    refine ⟨A+c*B,by positivity,fun j b ht x v => ?_⟩
    refine (sum_derivative ((Classical.transform_smooth hG.smooth ε T x v).comp b.smooth_coordinates)
      ((Classical.transform_smooth (h.rapid j).smooth ε T x v).comp b.smooth_coordinates) hc.le 0 m).trans ?_
    simpa only [mul_one] using combine_bound (A := A) hc.le hB zero_le_one
      (by rw [mul_one]; exact ha b ht x v)
      (by rw [mul_one]; exact hb j b ht x v)

/-- Both density branches give admissible data with each background in the
regular family. The approximations differ only by their upper cutoff. -/
theorem prepared (_hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (b : Bool) (hT' : 0 ≤ T')
    (hG : Regular.Background ε T T' δ u A) (ha : a ∈ Regular.parameters ε) :
    ∀ᶠ N in atTop, ∀ c > (0:ℝ), ∀ {F : Gas},
      (∀ x v, F 0 x v = A a 0 x v + c * series ε T S (exponent b) N 0 x v) →
      Classical.Data ε T F (fun j => A a + c • segment ε T S (exponent b) N j) := by
  have hd : exponent b ∈ Icc (-(1:ℝ)/256) (1/128) := ⟨exponent_lower b,exponent_upper b⟩
  have hz : (0:ℝ) ∈ Icc 0 T' := ⟨le_rfl,hT'⟩
  have hA : Rapid (Function.uncurry (A a 0)) := by
    refine ⟨hG.phase a ha 0 hz,?_⟩
    intro m k
    obtain ⟨C,hC,hc⟩ := hG.velocity m k
    exact ⟨C,hC,hc a ha 0 hz⟩
  obtain ⟨R,hR,hr⟩ := hG.support
  filter_upwards [prepared_of_rapid S hε hT hd] with N hN
  exact hN hA ⟨R,hR,hr a ha⟩

/-- In particular the datum of every compensated perturbation in (5.1)
admits the prescribed smooth approximations. -/
theorem compensated (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (b : Bool) (hT' : 0 ≤ T')
    (hG : Regular.Background ε T T' δ u A) (ha : a ∈ Regular.parameters ε) :
    ∀ᶠ N in atTop, ∀ {U B c δ' : ℝ} {F : Gas},
      Mild.Perturbation ε T U B c δ' b (A a) (series ε T S (exponent b) N) F →
      Classical.Data ε T F (fun j => A a + Real.exp (T / ε ^ 2) •
        segment ε T S (exponent b) N j) := by
  filter_upwards [prepared hS hε hT b hT' hG ha] with N hn U B c δ' F hF
  exact hn _ (Real.exp_pos _) hF.initial

end BoltzmannBlowup.Fluid.GaussianPulse
