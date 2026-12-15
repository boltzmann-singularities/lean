module

public import BoltzmannBlowup.Fluid.GaussianPulse.Construction.Result
public import BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Sharp
public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Main

/-!
# From the printed Gaussian to the actual gas

For Theorem 1 (iii)–(iv) (`th:main`), the lower cutoff may be chosen after fixing
the Knudsen number and the pulse tolerance. The constants in the curvature
argument must be chosen before the Knudsen number. This order is built into
`eventually_realizes`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open BoltzmannBlowup.Fluid.Regular

/-- What is required of the pulse for all perturbations of suitably close
regular backgrounds at a fixed Knudsen number. The density-normalisation
condition and the small velocity error are used only in the second case. -/
def Realizes (ε T η : ℝ) (w : Field) (b : Bool) (H : Gas) : Prop :=
  ∀ {U S B c δ a d : ℝ} {G : ℝ → Gas} {u : Field} {F : Gas},
    T < U → U ≤ T+1 → S < T → 0 < B → 0 < c → 0 < δ →
    Continuous (u 0) → Background ε T U d u G → a ∈ parameters ε →
    Pulse.Bounds ε T δ b H → Mild.Perturbation ε T U B c δ b (G a) H F →
    Small ε S (G a) F → Heavy F → (b = true → rho F T 0 = 1) →
    (b = true → ∀ t ∈ Ico 0 T, (∫ v, |F t 0 v - M v|) ≤ η) →
      Realization ε T U S d u w b F

variable {T : ℝ} {w : Field} {P : Packets}

/-- All sufficiently small positive Knudsen numbers allow both singular
behaviours with the exact dyadic superposition and the same packets. -/
theorem eventually_realizes (hT : 0 < T) (hw : Profile T w)
    (hP : Slow P) (hp : Tracks T w P) :
    ∃ η > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ b : Bool, ∀ᶠ N in atTop,
      Realizes ε T η w b (series ε T P (exponent b) N) := by
  obtain ⟨η,hη,ε₀,hε₀,hrate⟩ := unit_rate_series hP hT
  refine ⟨η,hη,?_⟩
  filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (gt_mem_nhds hε₀) :
    Iio ε₀ ∈ 𝓝[>] (0:ℝ))] with ε hε he b
  change 0 < ε at hε
  filter_upwards [hrate ε ⟨hε,he⟩,regularity P hε hT b,initial_data hP hε hT b,
    trace_slices hP hε hT b,matching hP hp hε hT hw b,current_slice P hε T b,
    concentration hP hε T,rho_smooth hP hε T true,density_gradient hP hε T]
    with N hrate' hreg hi htr hmatch hsl hcon hρ hgrad
  intro U S B c δ a d G u F hU hU' hS hB hc hδ hu hG ha hH hF hs hh h₀ hclose
  have hg := hG.toRegularFamily
  have hf := (hi (hg.initial (hT.le.trans hU.le) ha) _ (Real.exp_pos _).le hF.initial).1
  have hr := hreg hU.le hB hG ha hF
  have he := perturbed_classical hε hT hU.le hU' hB.le hF hr
  obtain ⟨ht,-,hd⟩ := Moments.perturbation hε hT.le hU.le hU' le_rfl hg ha hB hc hδ hH hF
  have hk := Mild.attenuation hε hT hU.le hU' hB hδ.le hg ha hF
  have hper := Perturb.output hε hT hU.le hU' hB hδ.le hg ha hH hF hr hk
  have hj := Current.comparison_of_free hε hT hU.le hU.le hB.le hw hg ha hH hsl
    (fun _ h => hmatch.1 _ h.2) hmatch.2 hF hr hper (hd hper.spatial)
  have ho : FocusTrace.Slices T b (series ε T P (exponent b) N) := ⟨htr.1,htr.2⟩
  refine ⟨ready hε hT hU.le hS hu hG ha hs hf he (ht.mono hU.le),hj.matches hT hw,
    perturbed_continued hε hT hU hU' hB.le hF ht,?_,hh,
    ho.transfer hT hU.le hg ha hB.le hc hδ.le hH hF,
    ⟨ht,B,c,hB,hc,hF.toSolution,hF.lower⟩⟩
  cases b with
  | false => exact concentrates_of_free hε hT hU.le hB.le hc hH hcon hF he
  | true =>
    obtain ⟨_,h₃,h₂⟩ := hrate' hU.le hU' hB hc hδ hG ha hH hF (hclose rfl)
    exact bounded_density_of_rate hT hU.le hB.le hδ.le hw hg ha hρ
      (fun i R => (hgrad i R).2) hF hr hj (h₀ rfl) h₃ h₂

end BoltzmannBlowup.Fluid.GaussianPulse
