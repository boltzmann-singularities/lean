module

public import BoltzmannBlowup.Fluid.PacketJets.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Local interpolation of pure derivative bounds

To transfer the separate estimates of a packet to mixed derivatives
in (3.2), `eq:liftdecay`, localise a smooth function to a fixed ball
in parameter space. The uniform derivatives on each line are measured
with respect to its real parameter. The lemma `local_bound` uses only
directions whose projections cover the frequency space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.PacketJets

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restriction of a smooth function to a line through a given point. -/
def line (f : E → ℝ) (x w : E) (s : ℝ) : ℝ := f (x + s • w)

private theorem line_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x w : E) :
    ContDiff ℝ ∞ (line f x w) := hf.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => x + s • w))

private theorem along_line {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x w : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ f) x (fun _ => w)‖ ≤
      ‖iteratedFDeriv ℝ j (line f x w) 0‖ := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ w
  let F := fun z => (Complex.ofRealLI ∘ f) (x+z)
  have hF : ContDiff ℝ ∞ F :=
    (Complex.ofRealCLM.contDiff.comp hf).comp (contDiff_const.add contDiff_id)
  have he := (iteratedFDeriv ℝ j (F ∘ L) 0).le_opNorm (fun _ => (1:ℝ))
  have hi : ‖iteratedFDeriv ℝ j (F ∘ L) 0‖ = ‖iteratedFDeriv ℝ j (line f x w) 0‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left (line_smooth hf x w).contDiffAt (by simp)
  rw [hi,L.iteratedFDeriv_comp_right hF _ (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero] at he
  simpa only [L,ContinuousLinearMap.toSpanSingleton_apply,one_smul,F,
    iteratedFDeriv_comp_add_left,add_zero,norm_one,Finset.prod_const_one,mul_one] using he

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem line_integral {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hs : tsupport (Complex.ofRealLI ∘ f) ⊆ Metric.closedBall (0:E) R)
    (w : E) (j : ℕ) {B : ℝ} (hb : ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ j (line f x w) 0‖ ≤ B) :
    (∫ x, ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ f) x (fun _ => w)‖) ≤
      volume.real (Metric.closedBall (0:E) R) * B := by
  let s := Metric.closedBall (0:E) R
  have hm : MeasurableSet s := measurableSet_closedBall
  have hi : Integrable (s.indicator (fun _ => B)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  rw [← smul_eq_mul,← integral_indicator_const B hm]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact (along_line hf x w j).trans (hb x (by
      simpa only [s,Metric.mem_closedBall,dist_zero_right] using hx))
  · have hz : iteratedFDeriv ℝ j (Complex.ofRealLI ∘ f) x = 0 := by
      by_contra! h
      exact hx (hs (support_iteratedFDeriv_subset j (Function.mem_support.mpr h)))
    simp [hx,hz]

/-- The derivative at the centre of a ball is uniformly bounded if
each frequency admits one direction with a large projection and
uniform bounds on the corresponding lines throughout the ball. -/
theorem local_bound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {R D : ℝ} (hR : 0 < R) (hD : 1 ≤ D) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ f : E → ℝ, ContDiff ℝ ∞ f → ∀ B : ℝ, 0 ≤ B →
      (∀ ξ : E, ∃ w : E, ‖w‖ ≤ D ∧ ‖ξ‖ ≤ 2 * |⟪ξ,w⟫| ∧ ∀ x, ‖x‖ ≤ R →
        Through (line f x w) 0 (m+(Module.finrank ℝ E+1)) B) →
      ‖iteratedFDeriv ℝ m f 0‖ ≤ C * B := by
  let n := m + (Module.finrank ℝ E + 1)
  let χ : ContDiffBump (0:E) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have hs : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨A,hA,ha⟩ := Pulse.jet_ball hs n R
  obtain ⟨C,hC,hc⟩ := directional_bound E m
  let V := volume.real (Metric.closedBall (0:E) R)
  have hV : 0 ≤ V := measureReal_nonneg
  have hD' : 0 < D := zero_lt_one.trans_le hD
  let c := V * ((2:ℝ)^n * (A*D^n))
  have hp : 0 ≤ c := by unfold c; positivity
  refine ⟨C*(c+1),by positivity,fun f hf B hB hb => ?_⟩
  let g := fun x => χ x * f x
  have hg : ContDiff ℝ ∞ g := hs.mul hf
  have he : g =ᶠ[𝓝 0] f := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    exact (congrArg (fun a => a * f x) hx).trans (one_mul _)
  have ht : Function.support (Complex.ofRealLI ∘ g) ⊆ Metric.closedBall (0:E) R := by
    intro x hx
    by_contra hn
    have hz := χ.zero_of_le_dist (le_of_not_ge (fun h => hn (Metric.mem_closedBall.mpr h)))
    exact hx (by simp [g,hz])
  have hi : ContDiff ℝ ∞ (Complex.ofRealLI ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  rw [← (he.iteratedFDeriv ℝ m).eq_of_nhds,← Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    hg.contDiffAt (by simp : (m:ℕ∞ω) ≤ ∞),mul_assoc]
  refine hc _ hi (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ht)
    _ (by positivity) ?_
  intro ξ
  obtain ⟨w,hw,hξ,h⟩ := hb ξ
  refine ⟨w,hξ,fun j hj => ?_⟩
  have hjet (x : E) (hx : ‖x‖ ≤ R) : ‖iteratedFDeriv ℝ j (line g x w) 0‖ ≤
      (2:ℝ)^n * (A*D^n) * B := by
    refine le_trans (Pulse.jet_mul (line_smooth hs x w) (line_smooth hf x w)
      (A := A*D^n) (B := B) ?_ (fun i hi => h x hx i (hi.trans hj))) ?_
    · intro i hi
      have hu := hi.trans hj
      refine (Pulse.jet_affine hs (ContinuousLinearMap.toSpanSingleton ℝ w) x i).trans ?_
      rw [ContinuousLinearMap.norm_toSpanSingleton]
      exact mul_le_mul (ha x hx i hu) ((pow_le_pow_left₀ (norm_nonneg _) hw i).trans
        (pow_le_pow_right₀ hD hu)) (by positivity) hA.le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) (by positivity)) hB
  refine (line_integral hg (closure_minimal ht Metric.isClosed_closedBall) w j hjet).trans ?_
  rw [← mul_assoc V]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

end BoltzmannBlowup.Fluid.PacketJets
