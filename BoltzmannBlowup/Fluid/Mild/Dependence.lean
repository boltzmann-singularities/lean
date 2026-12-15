module

public import BoltzmannBlowup.Fluid.Mild.Flow

/-!
# Continuous dependence in the transported norm

Section 5, `eq:datum` and `eq:control`. Stability in the envelope gives
uniform convergence for the pulse truncations and joint continuity
in the preparation parameter, time and phase variables.
The main declarations are `joint_parameters` and `truncations_converge`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Fluid.Regular (parameters)

namespace BoltzmannBlowup.Fluid.Mild

/-- Convergence uniformly on the closed slab relative to the weight W. -/
def Converges {ι : Type*} (l : Filter ι) (U : ℝ) (W : Gas) (F : ι → Gas) (G : Gas) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in l, Control U W (F i - G) η

variable {ε T U B c δ : ℝ} {bounded : Bool}

/-- Dependence in the transported norm follows from dependence of the
initial data in the corresponding initial weight. -/
theorem converges_of_initial {ι : Type*} {l : Filter ι} {F : ι → Gas} {G : Gas}
    (hε : 0 < ε) (hT : 0 < T) (hU : U ≤ T + 1) (hB : 0 < B)
    (hf : ∀ᶠ i in l, Solution ε T U B (F i)) (hg : Solution ε T U B G)
    (hi : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ x v,
      |F i 0 x v - G 0 x v| ≤ η * envelope ε T 0 x v) :
    Converges l U (envelope ε T) F G := by
  obtain ⟨C,hC,hc⟩ := stability hε hT hU hB
  intro η hη
  have hn := div_pos hη hC
  filter_upwards [hf,hi (η / C) hn] with i hs hd
  have he := hc hs hg hn.le hd
  rw [mul_div_cancel₀ _ hC.ne'] at he
  exact he

/-- Parameter dependence in the weighted norm for both density branches. -/
theorem parameter_converges {G F : ℝ → Gas} {H : Gas}
    (hε : 0 < ε) (hT : 0 < T) (hu : 0 ≤ U) (hU : U ≤ T + 1)
    (hG : Regular.RegularFamily ε U G) (hB : 0 < B)
    (hF : ∀ b ∈ parameters ε, Perturbation ε T U B c δ bounded (G b) H (F b))
    (a : ℝ) (ha : a ∈ parameters ε) :
    Converges (𝓝[parameters ε] a) U (envelope ε T) F (F a) := by
  refine converges_of_initial hε hT hU hB ?_ (hF _ ha).toSolution ?_
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact (hF _ hb).toSolution
  intro η hη
  filter_upwards [self_mem_nhdsWithin,hG.dependence a ha η hη] with b hb h
  intro x v
  rw [(hF _ hb).initial, (hF _ ha).initial, add_sub_add_right_eq_sub]
  exact (power_eight (h 0 ⟨le_rfl,hu⟩ x v)).trans
    (mul_le_mul_of_nonneg_left (power_eight_envelope _ _ _ _ _) hη.le)

/-- Joint continuity of the entire solution family, including the
characteristic trace at the focusing time. -/
theorem joint_parameters {G F : ℝ → Gas} {H : Gas}
    (hε : 0 < ε) (hT : 0 < T) (hU : U ≤ T + 1)
    (hG : Regular.RegularFamily ε U G) (hB : 0 < B)
    (hF : ∀ b ∈ parameters ε, Perturbation ε T U B c δ bounded (G b) H (F b)) :
    ContinuousOn (fun p : ℝ × ℝ × Phase => F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (parameters ε ×ˢ (Icc 0 U ×ˢ univ)) := by
  intro p hp
  have hu := hp.2.1.1.trans hp.2.1.2
  have h₁ : ContinuousWithinAt Prod.fst (parameters ε ×ˢ (Icc 0 U ×ˢ (univ : Set Phase))) p :=
    continuous_fst.continuousWithinAt
  have h₂ : ContinuousWithinAt Prod.snd (parameters ε ×ˢ (Icc 0 U ×ˢ (univ : Set Phase))) p :=
    continuous_snd.continuousWithinAt
  have ha := (h₁.tendsto_nhdsWithin (fun _ h => h.1))
  have hb := ((hF _ hp.1).continuous p.2 hp.2).comp h₂ (fun _ h => h.2)
  refine Metric.tendsto_nhds.mpr (fun η hη => ?_)
  have hd := parameter_converges hε hT hu hU hG hB hF p.1 hp.1 (η / 4) (by positivity)
  filter_upwards [self_mem_nhdsWithin,ha.eventually hd,
    Metric.tendsto_nhds.mp hb (η / 2) (by positivity)] with q hq hd' hb'
  refine (dist_triangle _ (F p.1 q.2.1 q.2.2.1 q.2.2.2) _).trans_lt ?_
  have hr : dist (F q.1 q.2.1 q.2.2.1 q.2.2.2) (F p.1 q.2.1 q.2.2.1 q.2.2.2) ≤ η / 2 := by
    rw [Real.dist_eq]
    exact (hd' q.2.1 hq.2.1 q.2.2.1 q.2.2.2).trans
      ((mul_le_mul_of_nonneg_left (envelope_le_two _ _ _ _ _) (by positivity)).trans_eq
        (by ring))
  exact (add_lt_add_of_le_of_lt hr hb').trans_eq (add_halves η)

/-- Uniform convergence of the truncated solutions in the W norm. -/
theorem truncations_converge {G F H : Gas} {J P : ℕ → Gas}
    (hε : 0 < ε) (hT : 0 < T) (hU : U ≤ T + 1) (hB : 0 < B)
    (hf : Perturbation ε T U B c δ bounded G H F)
    (hp : ∀ j, Perturbation ε T U B c δ bounded G (J j) (P j))
    (hj : ∀ j x v, J j 0 x v ≤ H 0 x v)
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ x v,
      H 0 x v - J j 0 x v ≤ η * narrow ε T decayP 0 x v) :
    Converges atTop U (envelope ε T) P F := by
  refine converges_of_initial hε hT hU hB
    (Eventually.of_forall fun j => (hp j).toSolution) hf.toSolution ?_
  intro η hη
  have he := Real.exp_pos (T / ε ^ 2)
  filter_upwards [hc _ (div_pos hη he)] with j h
  intro x v
  rw [abs_sub_comm, hf.initial, (hp j).initial, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos he, abs_of_nonneg (sub_nonneg.mpr (hj _ _ _))]
  refine (mul_le_mul_of_nonneg_left (h x v) he.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ he.ne']
  exact mul_le_mul_of_nonneg_left (narrow_le_envelope _ _ _ _ _) hη.le

end BoltzmannBlowup.Fluid.Mild
