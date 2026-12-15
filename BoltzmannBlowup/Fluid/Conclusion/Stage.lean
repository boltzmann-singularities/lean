module

public import BoltzmannBlowup.Fluid.Conclusion.Fixed
public import BoltzmannBlowup.Fluid.Conclusion.Sequence
public import BoltzmannBlowup.Fluid.Thermal.Main

/-!
# One stage of the common diagonal

In §6 of the fluid manuscript (`sec:conclude`), the heat seed can be
fixed before choosing the parabolic scale. The solutions in both density
alternatives have precisely the data in `eq:datum` on top of the same
family of local Maxwellians. Parameter zero gives the smooth comparison.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Parabolic

/-- The three solutions at stage n of the sequence. The scalar seed is
common to all stages and is independent of the Knudsen number. -/
structure Stage (ε T : ℝ) (u w : Field) (ψ : Vel → ℝ) (n : ℕ) (G : ℝ → Gas) : Prop where
  /-- The transported temperature and sharp estimates of (2.1)–(2.2). -/
  preparation : ∃ θ, Thermal.Heat (U T n) (rescaled u n) θ ∧ θ 0 = ψ ∧ 0 < θ T 0 ∧
    ∃ C > (0:ℝ), (2*C+1) * Real.sqrt ε < θ T 0 / 4 ∧
      Thermal.Prepared ε (U T n) C (rescaled u n) θ G
  /-- The background is ready for the choice of the fast-particle amplitude. -/
  background : Regular.Background ε T (U T n) (accuracy n) (rescaled u n) G
  /-- Both pulse constructions with the exact same seed. -/
  singular : ∀ b : Bool, ∃ F, Focused ε T (U T n) (S T n) (accuracy n) (rescaled u n) w b F ∧
    ∃ a ∈ Regular.parameters ε, ∃ δ > (0:ℝ), ∃ H : Gas, Incoming ε T w b δ H ∧
      (b = false → a = 0) ∧ ∀ x v, F 0 x v = Thermal.initial ε (rescaled u n 0) ψ a x v +
        Real.exp (T / ε ^ 2) * H 0 x v
  /-- The regular gas at zero thermal amplitude extends smoothly past T. -/
  regular : Ready ε T (S T n) (accuracy n) (rescaled u n) (G 0) ∧ SmoothThrough ε T (G 0)

/-- For each parabolic scale, all sufficiently small Knudsen numbers admit
both singular families and the smooth comparison. -/
theorem eventual_stage {T : ℝ} {u w : Field} {ψ : Vel → ℝ} (hT : 0 < T)
    (hu : NS T u) (hw : Profile T w) (hψ : Thermal.Seed ψ) (n : ℕ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ G, Stage e T u w ψ n G := by
  obtain ⟨p,hp⟩ := Parabolic.extend hT hu n
  have ht : S T n ∈ Ico 0 T := ⟨(S_pos hT n).le,S_lt hT n⟩
  have h₀ : (0:ℝ) ∈ Icc 0 (U T n) := ⟨le_rfl,(hT.trans (U_gt hT n)).le⟩
  have hcont : Continuous (rescaled u n 0) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => ((hp.velocity i).smooth 0 h₀).continuous)
  obtain ⟨θ,hh,hθ,hm,C,hC,hs⟩ :=
    Thermal.background hT (U_gt hT n) hp hψ (accuracy_pos n)
  filter_upwards [self_mem_nhdsWithin,hs] with e he h
  obtain ⟨G,hP,hsmall,hG⟩ := h
  refine ⟨G,⟨θ,hh,hθ,hm,C,hC,hsmall,hP⟩,hG,fun b => ?_, through_zero he hT (U_gt hT n) ht.2 hcont hG⟩
  obtain ⟨F,hf,a,ha,δ,hd,H,hH,hzero,hi⟩ :=
    focused_perturbation he hT (U_gt hT n) (U_le T n) ht hcont hG hw b
  exact ⟨F,hf,a,ha,δ,hd,H,hH,hzero,fun x v => by rw [hi, hP.initial_eq a ha, hθ]⟩

end BoltzmannBlowup.Fluid
