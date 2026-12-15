module

public import BoltzmannBlowup.Fluid.TruncatedJets.Ordinary

/-!
# Continuous dependence in the stronger weight before the focus

§5.2, `eq:control`. On every shorter interval the gain and mass estimates for the
stronger envelope give uniform stability directly in this weight. The
initial differences converge in the narrow part alone, so no velocity
power is lost in the limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one)
open BoltzmannBlowup.Fluid.Gain
namespace BoltzmannBlowup.Fluid.TruncatedJets


variable {ε T S B D : ℝ} {F : Gas} {P : ℕ → Gas}

/-- The stronger envelope is preserved exactly in every free flight. -/
theorem short_flight_weight (ε T S : ℝ) :
    Mild.FlightWeight ε S 1 (Classical.weight ε T) := by
  refine ⟨zero_lt_one,fun _ _ _ _ => (Classical.weight_pos ..).le,fun t _ s _ x v => ?_⟩
  rw [Classical.weight_flight,one_mul]

/-- Lipschitz control for the collision operator at a single position. -/
theorem short_lip (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 S, ∀ x, Lip ε D K (Classical.weight ε T t x) := by
  obtain ⟨A,hA,ha⟩ := short_gain hε hS hST
  obtain ⟨C,hC,hc⟩ := short_moment hε hS hST
  refine ⟨1 + (ε ^ 2)⁻¹ * (2 * A * D + 2 * C * D), by positivity,
    fun t ht x => lip_of_bounds ε hD (fun v => (Classical.weight_pos ..).le)
      (fun v => (ha t ht x v).enlarge
        (mul_le_mul_of_nonneg_left (power_le_short ..) hA.le)) ((hc t ht x).mono ?_)⟩
  intro v
  rw [abs_of_pos (Classical.weight_pos ..)]
  exact le_mul_of_one_le_left (short_pos ..).le (one_le_pow₀ (bracket_one v))

/-- Stability in the stronger envelope, uniform for solutions with the given bound. -/
theorem short_stability (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F G : Gas}, Mild.Solution ε T S B F → Mild.Solution ε T S B G →
      Mild.Control S (Classical.weight ε T) F D → Mild.Control S (Classical.weight ε T) G D →
      ∀ {η : ℝ}, 0 ≤ η → (∀ x v, |F 0 x v - G 0 x v| ≤ η * Classical.weight ε T 0 x v) →
      Mild.Control S (Classical.weight ε T) (F-G) (C*η) := by
  obtain ⟨K,hK,h⟩ := short_lip hε hS hST hD
  refine ⟨2 * Mild.clock T (2 * (K * 1)) S,mul_pos zero_lt_two (Mild.clock_pos ..),?_⟩
  intro F G hf hg hF hG η hη hi
  have hs := hf.volterra_sub (W := Classical.weight ε T) (K := K) hg hi
    (fun t ht x a ha hd v => (h t ht.1 x (hf.weighted.joint.measurable ht.1 x)
      (hg.weighted.joint.measurable ht.1 x) (hF t ht.1 x) (hG t ht.1 x) ha hd v).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hK.le ha)
        (timeWeight_one ht.2)) (Classical.weight_pos ..).le))
  have he := Mild.volterra_bound (hS.trans hST.le) hK.le hη (short_flight_weight ..) hs
    ⟨D+D,add_nonneg hD hD,fun t ht x => Mild.sub_control (hF t ht x) (hG t ht x)⟩
  exact fun t ht x v => (he t ht x v).trans_eq (by ring)

/-- Common bound at order zero for the exact and limiting solutions. -/
theorem Uniform.control (h : Uniform ε T S P) (hS : S ∈ Ico 0 T)
    (hr : Classical.Regularity ε T F) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ j, Mild.Control S (Classical.weight ε T) (P j) A) ∧
      Mild.Control S (Classical.weight ε T) F A := by
  obtain ⟨C,hC,hc⟩ := h.ordinary 0
  obtain ⟨E,hE,he⟩ := hr.bound 0 S hS
  refine ⟨C+E,by positivity,fun j t ht x v => ?_,fun t ht x v => ?_⟩
  · have hb := hc j t ht x v
    rw [Classical.jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE)
      (Classical.weight_pos ..).le)
  · have hb := he t ht x v
    rw [Classical.jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC)
      (Classical.weight_pos ..).le)

/-- Strong convergence of the exact truncations before the focus in W∗. -/
theorem Uniform.converges (h : Uniform ε T S P) (hε : 0 < ε) (hS : S ∈ Ico 0 T)
    (hr : Classical.Regularity ε T F) (hf : Mild.Solution ε T S B F)
    (hp : ∀ j, Mild.Solution ε T S B (P j))
    (hi : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ x v,
      |P j 0 x v - F 0 x v| ≤ η * Classical.weight ε T 0 x v) :
    Mild.Converges atTop S (Classical.weight ε T) P F := by
  obtain ⟨D,hD,hP,hF⟩ := h.control hS hr
  obtain ⟨C,hC,hc⟩ := short_stability (B := B) hε hS.1 hS.2 hD
  intro η hη
  filter_upwards [hi _ (div_pos hη hC)] with j hj
  have hz := hc (hp j) hf (hP j) hF (div_pos hη hC).le hj
  rwa [mul_div_cancel₀ _ hC.ne'] at hz

end BoltzmannBlowup.Fluid.TruncatedJets
