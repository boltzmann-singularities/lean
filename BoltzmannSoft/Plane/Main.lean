module

public import BoltzmannSoft.Plane.Singularity.Density
public import BoltzmannSoft.Plane.Conservation.Continuation
public import BoltzmannSoft.Plane.Conservation.Vector
public import BoltzmannSoft.Plane.Conservation.Spacetime

/-!
# Remark 4, kinetic focusing in dimension two

`planarFocusingStatement_holds` proves the planar version of `eq:loss` (1.3)
at the end of §2.6. The angular law is normalised against the uniform
probability measure on the circle. Here p = 2 + γ, a = (2 − γ)/2 and
β = 1/16. The witness is again a positive continuous conservative
mild solution with finite mass, kinetic energy, spatial second moment
and absolute entropy. For γ > −1 the same witness works at all times.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace BoltzmannSoft.Plane

/-- Planar version of the smallness threshold in §2.2. -/
def amplitudeThreshold (γ T : ℝ) : ℝ :=
  (1 / 16) / lineBound γ (max 2 T) (min 1 (2 + γ) / 2)

/-- Parameters for the planar construction with a prescribed finite horizon T. -/
def parameters {γ : ℝ} (hγ : -2 < γ) (hneg : γ < 0) (T : ℝ) (b : AngularKernel) : Kernel :=
  ⟨γ, hγ, hneg, max 2 T, le_max_left _ _, b⟩

/-- A planar solution with the two limits of the dimension-two remark. -/
structure FocusingSolution (k : Kernel) (d : ℝ) (f : Gas) : Prop where
  /-- Initial values are attained at every phase point. -/
  initial : ∀ x v, f 0 x v = datum k d x v
  /-- The continuation is jointly continuous. -/
  continuous : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)
    (solutionTimes k ×ˢ univ)
  /-- The integrated equation and conservation on each compact slab. -/
  extension : ∀ T : ℝ, inTime k T → ConservativeMildOn k d T f
  /-- The solution is positive everywhere on the slab and obeys the profile bound. -/
  bounds : ∀ t ∈ solutionTimes k, ∀ x v, 0 < f t x v ∧ f t x v ≤ 2 * d * profile k v
  /-- Mass, kinetic energy, spatial second moment and absolute entropy are finite. -/
  integrals : ∀ t ∈ solutionTimes k,
    let g := fun z : Vel × Vel => f t z.1 z.2
    Integrable g (volume.prod volume) ∧
    Integrable (fun z => ‖z.2‖ ^ 2 * g z) (volume.prod volume) ∧
    Integrable (fun z => ‖z.1‖ ^ 2 * g z) (volume.prod volume) ∧
    Integrable (fun z => g z * Real.log (g z)) (volume.prod volume)
  /-- The two one-sided limits at the origin in (1.3). -/
  breakdown : PointwiseBreakdown k f
  /-- The particle density also diverges. -/
  density_limit : Tendsto (fun t => density f t 0) (𝓝[<] 1) atTop
  /-- The central integrands are genuinely nonintegrable at time one. -/
  at_focus : ¬ Integrable (fun w => speed k w * f 1 0 w) ∧ ¬ Integrable (f 1 0)

/-- The Picard limit is a planar solution realising both singularities. -/
theorem focused_solution (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    FocusingSolution k d (focused k d) := by
  have hf := focused_fixedPoint k hd hs
  refine ⟨hf.initial, ?_, fun _ ht => hf.conservativeMildOn_global hd hs ht,
    fun t ht x v => ⟨hf.pos_global hd ht.1 x v ht.2, (hf.1.le t x v).trans
      (mul_le_mul_of_nonneg_left (envelope_le_profile k t x v) (by positivity))⟩,
    fun _ ht => hf.integrals_global hd hs ht.1 ht.2, hf.breakdown hd hs,
    hf.density_atTop hd hs, hf.nonintegrable_at_focus hd hs⟩
  rcases lt_or_ge (-1) k.γ with h | h
  · rw [solutionTimes_eq_Ici h]
    exact hf.continuousOn_future hd hs h
  · rw [solutionTimes_eq_Icc h]
    exact (show ContinuousOn _ _ from
      hf.continuousOn_global hd hs (L := k.T) (Or.inr le_rfl)).mono fun _ hz => hz.1

/-- Explicitly quantified dimension-two remark, including the global range. -/
def PlanarFocusingStatement : Prop :=
  ∀ (γ : ℝ) (hγ : -2 < γ) (hneg : γ < 0) (T : ℝ), 1 < T →
    0 < amplitudeThreshold γ T ∧
    (-1 < γ → ∀ U : ℝ, amplitudeThreshold γ T = amplitudeThreshold γ U) ∧
    ∀ (b : AngularKernel) (d : ℝ), 0 < d → d ≤ amplitudeThreshold γ T →
      let k := parameters hγ hneg T b
      Icc 0 T ⊆ solutionTimes k ∧ (-1 < γ → solutionTimes k = Ici 0) ∧
      (∀ x v, 0 < datum k d x v) ∧
      AnalyticOnNhd ℝ (fun z : Vel × Vel => datum k d z.1 z.2) univ ∧
      ∃ f, FocusingSolution k d f

/-- **Remark 4.** In two dimensions the limits (1.3) occur for every
−2 < γ < 0. For γ > −1 the mild solution exists for all future times. -/
theorem planarFocusingStatement_holds : PlanarFocusingStatement := by
  intro γ hγ hneg T _
  refine ⟨SmallData.threshold_pos (parameters hγ hneg T .isotropic), ?_, ?_⟩
  · intro h U
    simp only [amplitudeThreshold, lineBound, lineTimeCost, ite_eq_left h]
  intro b d hd hs
  let k := parameters hγ hneg T b
  have hT : inTime k T := Or.inr (le_max_right _ _)
  exact ⟨hT.subset, fun h => solutionTimes_eq_Ici (k := k) h, datum_pos hd k,
    datum_analytic k d, focused k d, focused_solution k hd hs⟩

end BoltzmannSoft.Plane
