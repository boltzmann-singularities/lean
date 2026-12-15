module

public import BoltzmannBlowup.Torus.Main
public import BoltzmannBlowup.TorusChallenge.Statement

/-!
# Theorem 1 of the periodic paper in the form of the Palomar challenge

Theorem 1 (`theo:main`) is translated and proved in `torus_challenge_statement`.
The standalone definitions of `BoltzmannBlowup.TorusChallenge.Statement` are
identified with those of `BoltzmannBlowup.Torus`: the profiles `B`, `D` and the
datum (1.2) (`eq:data`) agree after evaluating the constant kernel, and the
collision operator of (1.1) (`eq:boltz`) is the whole-space operator with the
kernel `Kernel.constant`, for which `‖v - w‖ ^ 0 = 1`. In
`torusChallenge_mildLine_iff` and `torusChallenge_conservativeMild_iff` the two
presentations of the mild equation and of the conservation laws agree on every
compact time interval for an arbitrary density. This equivalence applies in
both directions to give the global solution and to include every competitor
of the uniqueness clause. The Fourier coefficients, the Sobolev and Hölder
norms, the unit cell and the phase measure are the same by definition.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowup

open BoltzmannBlowupTorusChallenge Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

/-- The algebraic tail of the challenge is the library's `Torus.B`. -/
theorem torusChallenge_B (v : Vel) : B v = Torus.B v := by
  simp only [B, Torus.B, profile, degree, Torus.κ, Kernel.constant, add_zero, V, bracket,
    Real.rpow_ofNat]

/-- The concentration factor of the challenge is the library's `Torus.D`. -/
theorem torusChallenge_D (v : Vel) : D v = Torus.D v := by
  simp only [D, Torus.D, width, widthExponent, Torus.κ, Kernel.constant, sub_zero, V, bracket]

/-- The datum (1.2) of the challenge is the library's periodic datum. -/
theorem torusChallenge_initialDatum (d : ℝ) (x v : Vel) :
    initialDatum d x v = Torus.datum d x v := by
  simp only [initialDatum, Torus.datum, A, Torus.A, torusChallenge_B, torusChallenge_D]
  rfl

/-- The datum (1.2) of the challenge is the library's periodic datum, as functions. -/
theorem torusChallenge_initialDatum_eq : initialDatum = Torus.datum := by
  funext d x v
  exact torusChallenge_initialDatum d x v

/-- The gain integrand of the challenge is `gainTerm` with the constant kernel. -/
theorem torusChallenge_gainFactor (g : Vel → ℝ) (v : Vel) :
    gainFactor g v = gainTerm Torus.κ g g v := by
  funext z
  simp only [gainFactor, gainTerm, postV, postW, Torus.κ, Kernel.constant, Real.rpow_zero,
    one_mul]

/-- The gain of the challenge is the library's gain with the constant kernel. -/
theorem torusChallenge_gainAt (f : Gas) (t : ℝ) (x v : Vel) :
    gainAt (f t x) v = gain Torus.κ f f t x v := by
  simp only [gainAt, gain, torusChallenge_gainFactor]
  rfl

/-- For the constant kernel the collision frequency is the density of the slice. -/
theorem torusChallenge_loss (f : Gas) (t : ℝ) (x v : Vel) :
    loss Torus.κ f t x v = sliceDensity (f t x) := by
  simp only [loss, sliceDensity, Torus.κ, Kernel.constant, Real.rpow_zero, one_mul]

/-- The density of a slice is the library's mass density `ρ_f`. -/
theorem torusChallenge_sliceDensity (f : Gas) (t : ℝ) (x : Vel) :
    sliceDensity (f t x) = Torus.ρ f t x := rfl

/-- The right-hand side of (1.1) in the challenge is the library's `collisionRhs`. -/
theorem torusChallenge_collisionAt (f : Gas) (t : ℝ) (x v : Vel) :
    collisionAt (f t x) v = collisionRhs Torus.κ f t x v := by
  simp only [collisionAt, collisionRhs, torusChallenge_gainAt, torusChallenge_loss]

/-- Absolute convergence of both collision integrals in the two presentations. -/
theorem torusChallenge_finiteCollision (g : Vel → ℝ) (v : Vel) :
    FiniteCollision g v ↔
      Integrable (gainTerm Torus.κ g g v) collisionMeasure ∧ Integrable g := by
  rw [FiniteCollision, torusChallenge_gainFactor]
  rfl

/-- The conservation laws of the two presentations agree. -/
theorem torusChallenge_conserves (d : ℝ) (f : Gas) (t : ℝ) (W : Vel → ℝ) :
    Conserves d f t W ↔ Torus.ConservesMoment d f t W := by
  simp only [Conserves, Torus.ConservesMoment, torusChallenge_initialDatum_eq]
  rfl

/-- On each characteristic the two presentations of the mild equation are equivalent,
including the absolute integrability requirements in time and velocity. -/
theorem torusChallenge_mildLine_iff (d T : ℝ) (f : Gas) (z : Vel × Vel) :
    MildLine d T f z.1 z.2 ↔ Torus.MildLine d T f z := by
  have hloss : ∀ s, sliceDensity (f s (z.1 + s • z.2)) = loss Torus.κ f s (z.1 + s • z.2) z.2 :=
    fun s => (torusChallenge_loss f s _ z.2).symm
  simp only [MildLine, torusChallenge_finiteCollision, torusChallenge_gainAt, hloss,
    torusChallenge_collisionAt, torusChallenge_initialDatum]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩,
    fun h => ⟨h.velocity, h.gain_time, h.loss_time, h.equation⟩⟩

/-- The two formulations of a conservative mild solution on `[0,T] × 𝕋³ × ℝ³` are
equivalent for every density. -/
theorem torusChallenge_conservativeMild_iff (d T : ℝ) (f : Gas) :
    ConservativeMild d T f ↔ Torus.ConservativeMildOn d T f := by
  simp only [ConservativeMild, torusChallenge_conserves]
  constructor
  · rintro ⟨hb, hp, hn, hc, hl⟩
    exact ⟨hb, hp, hn, hc, hl.mono fun z hz => (torusChallenge_mildLine_iff d T f z).mp hz⟩
  · intro h
    exact ⟨h.borel, h.periodic, h.nonneg, h.conserved,
      h.lines.mono fun z hz => (torusChallenge_mildLine_iff d T f z).mpr hz⟩

/-- The cutoffs of the challenge are those of the library. -/
theorem torusChallenge_cutoff_iff (χ : Vel → Vel → ℝ) : Cutoff χ ↔ Torus.Cutoff χ :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun h => ⟨h.smooth, h.periodic, h.support, h.one⟩⟩

/-- Theorem 1 of the periodic paper with the definitions and quantifiers of `Challenge.lean`. -/
theorem torus_challenge_statement :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, ∃ C_T : ℝ → ℝ, ∀ d : ℝ, 0 < d → d ≤ ε₀ →
    (∀ x v, 0 < initialDatum d x v) ∧
    (∀ x v (k : Fin 3 → ℤ), initialDatum d (x + latticePoint k) v = initialDatum d x v) ∧
    AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum d z.1 z.2) univ ∧
    Integrable (fun z : R3 × R3 => ‖z.2‖ ^ 2 * initialDatum d z.1 z.2) torusMeasure ∧
    phaseSobolevSq (15 / 4) (initialDatum d) < ⊤ ∧
    ∃ f : Density,
      (∀ x v, f 0 x v = initialDatum d x v) ∧
      Periodic f ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, 0 < f t x v) ∧
      (∀ T : ℝ, 0 ≤ T → ConservativeMild d T f) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ y v, MildLine d T f y v) ∧
      (∀ (T : ℝ) (g : Density), ConservativeMild d T g →
        ∀ᵐ p : ℝ × R3 × R3 ∂(volume.restrict (Icc 0 T)).prod torusMeasure,
          f p.1 p.2.1 p.2.2 = g p.1 p.2.1 p.2.2) ∧
      ContinuousOn (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ) ∧
      (∀ t ∈ Ici (0 : ℝ),
        Integrable (fun z : R3 × R3 => f t z.1 z.2 * Real.log (f t z.1 z.2)) torusMeasure) ∧
      (∀ t₀ ∈ Ici (0 : ℝ), Tendsto
        (fun t => ∫ z : R3 × R3, V z.2 ^ 2 * |f t z.1 z.2 - f t₀ z.1 z.2| ∂torusMeasure)
        (𝓝[Ici 0] t₀) (𝓝 0)) ∧
      (∀ T : ℝ, ∀ t ∈ Icc 0 T, ∀ x v, f t x v ≤ C_T T * d * B v) ∧
      (∀ T : ℝ, ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, t ≠ 1 → ∀ x, sliceDensity (f t x) ≤ M t) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, f t x v ≤ C * d) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ 8 (fun z : R3 × R3 => f t z.1 z.2)) ∧
      (∀ j ≤ 8, ContinuousOn (fun p : ℝ × R3 × R3 =>
        iteratedFDeriv ℝ j (fun z : R3 × R3 => f p.1 z.1 z.2) p.2) (Ico 0 1 ×ˢ univ)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, FiniteCollision (f t x) v) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y v, HasDerivWithinAt (fun s => f s (y + s • v) v)
        (collisionAt (f t (y + t • v)) v) (Ici 0) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq (15 / 4) (f t) < ⊤) ∧
      (∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
        (fun t => phaseSobolevSq (15 / 4) (fun x v => f t x v - f t₀ x v))
        (𝓝[Icc 0 2] t₀) (𝓝 0)) ∧
      Tendsto (fun t => sliceDensity (f t 0)) (𝓝[<] 1) atTop ∧
      Tendsto (fun t => deriv (fun s => f s 0 0) t) (𝓝[<] 1) atBot ∧
      (∀ U : Set R3, IsOpen U → (0 : R3) ∈ U → ∀ α : ℝ, 1 / 2 < α → α < 1 →
        Tendsto (fun t => holderNorm α U (fun x => f t x 0)) (𝓝[<] 1) (𝓝 ⊤) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, holderNorm α U (fun x => f t x 0) < ⊤) ∧
        holderNorm α U (fun x => f 1 x 0) = ⊤) ∧
      (∀ χ : R3 → R3 → ℝ, Cutoff χ →
        (∀ s : ℝ, 4 < s → s ≤ 8 →
          Tendsto (fun t => mixedSobolevSq s (fun x v => χ x v * f t x v)) (𝓝[<] 1) (𝓝 ⊤) ∧
          ∀ t ∈ Ico (0 : ℝ) 1, mixedSobolevSq s (fun x v => χ x v * f t x v) < ⊤) ∧
        ∀ s : ℝ, 4 < s → mixedSobolevSq s (fun x v => χ x v * f 1 x v) = ⊤) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ∀ v, ContDiff ℝ 2 (fun x => f t x v) ∧
        holderNorm (1 / 2) univ (fun x => f t x v) ≤ ENNReal.ofReal (C * d)) ∧
      (∀ χ : R3 → R3 → ℝ, Cutoff χ →
        (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq 4 (fun x v => χ x v * f t x v) < ⊤) ∧
        ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
          (fun t => phaseSobolevSq 4 (fun x v => χ x v * (f t x v - f t₀ x v)))
          (𝓝[Icc 0 2] t₀) (𝓝 0)) := by
  obtain ⟨ε₀, hε₀, C, C_T, h⟩ := Torus.torusTheorem
  refine ⟨ε₀, hε₀, C, C_T, fun d hd hs => ?_⟩
  obtain ⟨hD, f, hf, hC⟩ := h d hd hs
  rw [torusChallenge_initialDatum_eq]
  refine ⟨hD.positive, hD.periodic, hD.analytic, hD.energy, hD.sobolev, f, hf.initial,
    hf.periodic, hf.positive, fun T hT => (torusChallenge_conservativeMild_iff d T f).mpr (hf.mild T hT),
    fun T hT y v => (torusChallenge_mildLine_iff d T f (y, v)).mpr (hf.lines T hT (y, v)),
    fun T g hg => hf.unique T g ((torusChallenge_conservativeMild_iff d T g).mp hg),
    hf.continuous, hf.entropy, hf.weighted, ?_, hf.densityL1, hC, hf.c1,
    hf.phaseDerivatives.1, hf.phaseDerivatives.2,
    fun t ht x v => (torusChallenge_finiteCollision (f t x) v).mpr (hf.collisions t ht x v), ?_,
    hf.sobolevContinuous.1, hf.sobolevContinuous.2, hf.breakdown.1, hf.breakdown.2, hf.holder,
    fun χ hχ => hf.sobolev χ ((torusChallenge_cutoff_iff χ).mp hχ), hf.holderEndpoint,
    fun χ hχ => hf.sobolevEndpoint χ ((torusChallenge_cutoff_iff χ).mp hχ)⟩
  · simpa only [torusChallenge_B] using hf.profile
  · simpa only [torusChallenge_collisionAt] using hf.pointwise

end BoltzmannBlowup
