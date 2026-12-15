module

public import BoltzmannBlowup.ChallengeStatement.Statement
public import BoltzmannBlowup.ChallengeStatement.Schwartz

/-!
# Theorem 1 in the form of the Palomar challenge

Theorem 1 (`theo:main`) and Remarks 2–3 (`rem:sobolev`, `rem:schwartz`) are translated
and proved in `challenge_statement`. In `mildLine_iff`, `conservativeMild_iff` and `mildCompetitor_iff`
the two presentations of the mild equation and conservation laws agree on every compact time interval
for an arbitrary density. This equivalence applies in both directions to give
the continuation and to include every competitor from the standalone statement.
All the remaining clauses use the same functions and measures by definition.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowup

open BoltzmannBlowupChallenge Set MeasureTheory Filter Topology
open scoped FourierTransform ContDiff

/-- On each characteristic the two presentations of the mild equation are equivalent,
including the absolute integrability requirements in time and velocity. -/
theorem mildLine_iff (k : Kernel) (d T : ℝ) (f : Gas) (z : Vel × Vel) :
    MildLine k.γ d T f z.1 z.2 ↔ MildCharacteristic k d T f z := by
  constructor
  · rintro ⟨hv, hg, hl, he⟩
    exact ⟨hv, hg, hl, he⟩
  · exact fun h => ⟨h.velocity, h.gain_time, h.loss_time, h.equation⟩

/-- The two formulations of a conservative mild solution with the chosen
Borel representative are equivalent. The comparison class is treated separately. -/
theorem conservativeMild_iff (k : Kernel) (d T : ℝ) (f : Gas) :
    ConservativeMild k.γ d T f ↔ ConservativeMildOn k d T f := by
  constructor
  · rintro ⟨hb, hn, hc, he⟩
    exact ⟨hb, hn, hc, he.mono fun z h => (mildLine_iff k d T f z).mp h⟩
  · intro h
    exact ⟨h.borel, h.nonneg, h.conserved,
      h.lines.mono fun z hz => (mildLine_iff k d T f z).mpr hz⟩

/-- Competitors in the two formulations have exactly the same hypotheses,
including nonnegativity up to null sets on each slice. -/
theorem mildCompetitor_iff (k : Kernel) (d T : ℝ) (g : Gas) :
    MildCompetitor k.γ d T g ↔ ConservativeMildAEOn k d T g := by
  constructor
  · rintro ⟨hn, hc, he⟩
    refine ⟨hn, hc, ?_⟩
    filter_upwards [he] with z hz
    exact ⟨hz.1, hz.2.1, hz.2.2⟩
  · intro hg
    refine ⟨hg.nonneg, hg.conserved, ?_⟩
    filter_upwards [hg.lines] with z hz
    exact ⟨hz.gain_time, hz.loss_time, hz.equation⟩

/-- Theorem 1 and Remarks 2–3 with the definitions and quantifiers of `Challenge.lean`. -/
theorem challenge_statement :
    0 < (1 / 2 ^ 16 : ℝ) ∧
    (∀ γ ε : ℝ, 0 ≤ γ → γ ≤ 1 → 0 < ε → ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ^ 16 ∧
      MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
      phaseNorm (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) < ε ∧
      (∫ z : R3 × R3, ‖z.2‖ ^ 2 * initialDatum γ d z.1 z.2 ∂volume.prod volume) < ε) ∧
    ∃ C c R₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ R₀ ∧
    ∀ γ d : ℝ, 0 ≤ γ → γ ≤ 1 → 0 < d → d ≤ 1 / 2 ^ 16 →
    (∀ x v, 0 < initialDatum γ d x v) ∧
    AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum γ d z.1 z.2) univ ∧
    ContDiff ℝ (⌊tailPower γ / widthPower γ⌋₊ : ℕ)
      (fun z : R3 × R3 => initialDatum γ d z.1 z.2) ∧
    (∀ j : ℕ, j ≤ ⌊tailPower γ / widthPower γ⌋₊ →
      ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j (fun p : R3 × R3 => initialDatum γ d p.1 p.2) z‖ ≤ M) ∧
    MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
    ∃ f : Density,
      (∀ x v, f 0 x v = initialDatum γ d x v) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, 0 < f t x v ∧ f t x v ≤ 2 * d * B γ v) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R3 × R3 => f z.1 z.2.1 z.2.2) (Ico 0 1 ×ˢ univ) ∧
      ContinuousSobolev (sobolevOrder γ) f ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, FiniteCollision γ (f t x) v) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y v, HasDerivWithinAt (fun s => f s (y + s • v) v)
        (collisionAt γ (f t (y + t • v)) v) (Ico 0 1) t) ∧
      (∀ T : ℝ, 0 ≤ T → ConservativeMild γ d T f) ∧
      (∀ t ∈ Ici (0 : ℝ), FiniteMoments f t) ∧
      (∀ g : Density, (∀ T ∈ Ico (0 : ℝ) 1, MildCompetitor γ d T g) →
        (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2)
          =ᵐ[(volume.restrict (Ico 0 1)).prod (volume.prod volume)]
            (fun p => g p.1 p.2.1 p.2.2)) ∧
      Tendsto (fun t => ∫ w : R3, ‖w‖ ^ γ * f t 0 w) (𝓝[<] 1) atTop ∧
      Tendsto (deriv (fun t => f t 0 0)) (𝓝[<] 1) atBot ∧
      (∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
        ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (derivativeOrder γ) (axisTrace f t) r|) ∧
      (∀ χ : R3 × R3 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        (∀ᶠ z in 𝓝 (0 : R3 × R3), χ z = 1) →
        ∀ s : ℝ, mixedThreshold γ < s → MixedLoss f s χ) ∧
      (∀ s : ℝ, mixedThreshold γ < s → s ≤ sobolevOrder γ → MixedLoss f s (fun _ => 1)) ∧
      ((∃ s : ℝ, mixedThreshold γ < s ∧ s ≤ sobolevOrder γ) ↔ 1 / 8 < γ) ∧
      (γ = 1 → MixedLoss f 6 (fun _ => 1)) ∧
      (γ = 0 → ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
        ∃ r r' : ℝ, |r| < δ ∧ |r'| < δ ∧ r < r' ∧
          M < |iteratedDeriv 2 (axisTrace f t) r' - iteratedDeriv 2 (axisTrace f t) r| /
            |r' - r| ^ (3 / 4 : ℝ)) ∧
      (γ = 0 → Tendsto (fun t => ∫ w : R3, f t 0 w) (𝓝[<] 1) atTop) ∧
      (0 < γ → Integrable (B γ) ∧ ∀ t ∈ Ici (0 : ℝ), ∀ x,
        Integrable (f t x) ∧ 0 ≤ (∫ w : R3, f t x w) ∧
        (∫ w : R3, f t x w) ≤ 2 * d * ∫ w : R3, B γ w) ∧
      SchwartzConclusion γ d C c R₀ f := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro γ ε hγ hγ' hε
    let k : Kernel := ⟨γ, hγ, hγ'⟩
    obtain ⟨d, hd, hs, hn, he⟩ := small_amplitude k hε
    have hE := he 0 le_rfl
    simp only [(focused_solution k hd hs).initial] at hE
    exact ⟨d, hd, hs, datum_phase_sobolev k d, hn, hE⟩
  obtain ⟨C,c,R₀,hC,hc,hR,hthree⟩ := remark_three
  refine ⟨C,c,R₀,hC,hc,hR,?_⟩
  intro γ d hγ hγ' hd hs
  let k : Kernel := ⟨γ, hγ, hγ'⟩
  have h₀ := initialRegularity_holds k hd
  have hf := focused_solution k hd hs
  have hm := focused_isMildFixedPoint k hd hs
  obtain ⟨hl, hh⟩ := focused_sobolev_loss k hd hs
  refine ⟨h₀.positive, h₀.analytic, h₀.differentiable, h₀.bounded, h₀.sobolev, focused k d,
    hf.initial, hf.bounds, hf.smooth, hf.sobolev, hf.collision, hf.equation,
    fun T _ => (conservativeMild_iff k d T _).mpr (hf.extension T), hf.integrals, ?_,
    hf.breakdown.1, hf.breakdown.2, hf.spatial, hl.1, hl.2.1, hl.2.2,
    fun hk => hard_mixed_blowup hk hl, hh, fun hk => hm.density_atTop hd hs hk,
    fun hk => ⟨hard_profile_integrable k hk, fun t _ => hm.density_bound hk t⟩,
    schwartz_statement hd hs (hthree k d hd hs)⟩
  exact fun g hg => hf.unique g fun T hT => (mildCompetitor_iff k d T g).mp (hg T hT)

end BoltzmannBlowup
