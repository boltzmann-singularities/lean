module

public import BoltzmannSoft.ChallengeStatement.Statement
public import BoltzmannSoft.Collision.Symmetrisation
public import BoltzmannSoft.Comparison.ExtendedEquivalence
public import BoltzmannSoft.MainTheorem

/-!
# Theorem 1 in Mathlib terms

`challenge_statement` proves the standalone formulation of `theo:main`
(1.1)–(1.4). We transfer both the solution and competitors to the raw
angular law via `mildLine_iff`, preserving the velocity integrability
conditions. The mixed norm uses the literal limsup in (1.4).
`mildCompetitor_iff_extended` identifies the comparison class with
the extended nonnegative formulation allowing infinite frequency.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology BoltzmannSoftChallenge

namespace BoltzmannSoft

variable {k : Kernel} {d T : ℝ} {f : Gas}

private theorem gainAt_eq (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) :
    gainAt k.γ k.angular.density (f t x) v = gain k f f t x v :=
  rawGain_eq_gain k f t x v

private theorem finiteCollision_iff (k : Kernel) (g : Vel → ℝ) (v : Vel) :
    FiniteCollision k.γ k.angular.density g v ↔
    Integrable (gainTerm k g g v) collisionMeasure ∧
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * g w) :=
  and_congr (rawGainTerm_integrable_iff k g v) Iff.rfl

private theorem collisionAt_eq (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) :
    collisionAt k.γ k.angular.density (f t x) v = collisionRhs k f t x v := by
  unfold collisionAt
  rw [gainAt_eq]
  rfl

/-- Equivalence of the two mild formulations with the actual and the
symmetrised angular law. It holds for competitors as well as solutions. -/
theorem mildLine_iff (k : Kernel) (d T : ℝ) (f : Gas) (y v : Vel) :
    MildLine k.γ d T k.angular.density f y v ↔ MildCharacteristic k d T f (y,v) := by
  simp only [MildLine, finiteCollision_iff, gainAt_eq, collisionAt_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.velocity, h.gain_time, h.loss_time, h.equation⟩⟩

private theorem mass_mild_of_competitor {g : Gas}
    (hg : MildCompetitor k.γ d T k.angular.density g) : MassMildOn k d T g :=
  ⟨hg.1, hg.2.1, hg.2.2.mono fun z hz => (mildLine_iff k d T g z.1 z.2).mp hz⟩

/-- The competitor class of the standalone statement coincides with the
extended nonnegative mild formulation, in which zero times an infinite
frequency is zero. Finiteness of the mass suffices for this equivalence. -/
theorem mildCompetitor_iff_extended :
    MildCompetitor k.γ d T k.angular.density f ↔ ExtendedMassMildOn k d T f := by
  rw [extendedMassMildOn_iff]
  exact ⟨mass_mild_of_competitor, fun h => ⟨h.nonneg, h.mass,
    h.lines.mono fun z hz => (mildLine_iff k d T f z.1 z.2).mpr hz⟩⟩

private theorem singularities (h : FocusingSolution k d f) : Singularities k.γ f := by
  refine ⟨?_, h.breakdown.2, h.density_limit, h.spatial, ?_⟩
  · change Tendsto (fun t => loss k f t 0 0) (𝓝[<] 1) atTop
    simpa only [loss_origin] using (show Tendsto (frequency k f) (𝓝[<] 1) atTop from h.breakdown.1)
  · intro χ hχ hc hone s hs
    exact ⟨fun _ ht => h.localised.integrable hχ hc hone hs ht,
      h.localised.limsup_eq_top hχ hc hone hs⟩

/-- Restriction from the constructed interval to the requested interval.
The restriction retains the same global representative when γ > −2. -/
theorem IsMildFixedPoint.solutionOn (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : inTime k T) :
    SolutionOn k.γ d T k.angular.density f := by
  have h := hf.focusing hd hs
  have he : times k.γ T ⊆ solutionTimes k :=
    fun _ ht => ⟨ht.1, ht.2.elim Or.inl hT.mono⟩
  refine ⟨h.initial, h.continuous.mono (prod_mono_left he), ?_, h.smooth, h.sobolev,
    ?_, ?_, singularities h⟩
  · intro t ht
    exact ⟨h.bounds t (he ht), h.integrals t (he ht), fun hn x v =>
      (finiteCollision_iff k _ _).mpr (h.collision t (he ht) hn x v)⟩
  · intro t ht x v
    rw [collisionAt_eq]
    exact h.equation t ht x v
  · intro L hL
    have hu := (he hL).2
    have hm := h.extension L hu
    exact ⟨⟨hm.borel, hm.conserved,
      fun y v => (mildLine_iff k d L f y v).mpr (hf.characteristic_global L (y,v) hu)⟩,
      fun g hg => h.unique L hu g (mass_mild_of_competitor hg)⟩

/-- The standalone statement of Theorem 1 for the unsymmetrised angular law. -/
theorem challenge_statement (γ : ℝ) (hγ : -3 < γ) (hneg : γ < 0) (T : ℝ) (hT : 1 < T) :
    0 < amplitude γ T ∧
    (-2 < γ → ∀ U : ℝ, amplitude γ T = amplitude γ U) ∧
    ∀ b : ℝ → ℝ, Measurable b → (∀ μ, 0 ≤ b μ) → (∫ μ in Icc (-1 : ℝ) 1, b μ) = 2 →
    ∀ d : ℝ, 0 < d → d ≤ amplitude γ T →
      (∀ x v, 0 < initialDatum γ d x v) ∧
      AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum γ d z.1 z.2) univ ∧
      MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
      ∃ f : Density, SolutionOn γ d T b f := by
  refine ⟨(focusingStatement_holds γ hγ hneg T hT).1,
    fun hg U => amplitudeThreshold_global hg T U, ?_⟩
  intro b hm hn hb d hd hs
  let k := parameters hγ hneg T ⟨b,hm,hn,hb⟩
  have hi := initialRegularity_holds k hd
  exact ⟨hi.positive, hi.analytic, hi.sobolev, focused k d,
    (focused_fixedPoint k hd hs).solutionOn hd hs (parameters_inTime hγ hneg T _)⟩

end BoltzmannSoft
