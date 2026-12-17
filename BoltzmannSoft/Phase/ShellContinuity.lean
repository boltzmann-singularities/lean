module

public import BoltzmannSoft.Phase.ShellSobolev
public import BoltzmannSoft.Phase.Interpretation

/-!
# Continuity of one dyadic velocity piece

The last lines of §2.4 in Theorem 1 (`theo:main`) invoke Gaussian
domination at fixed velocity radius. We first obtain L¹ continuity
in `field_mass_continuous`. Integration by parts for the difference
of two time slices at order four then gives phase H^s* continuity
in `localized_continuous`. This covers the full range s* ≤ 15/4.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
open BoltzmannSoft.Regular BoltzmannSoft.LineEstimate BoltzmannSoft.Helmholtz
open scoped ContDiff FourierTransform

namespace BoltzmannSoft

/-- Smooth integrable fields with all derivatives integrable are closed
under subtraction. -/
theorem Helmholtz.RegularField.sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F G : E → ℂ}
    (hF : RegularField F) (hG : RegularField G) : RegularField (F-G) := by
  have hc : ContDiff ℝ ∞ (F-G) := hF.smooth.sub hG.smooth
  refine ⟨hc,fun i => ?_⟩
  have hm : AEStronglyMeasurable _ volume := (hc.continuous_iteratedFDeriv (m := i) (by simp)).norm.aestronglyMeasurable
  refine ((hF.derivative i).add (hG.derivative i)).mono' hm (ae_of_all _ fun x => ?_)
  simp only [norm_norm, iteratedFDeriv_sub (hF.smooth.of_le (by simp : (i:ℕ∞ω) ≤ ∞))
    (hG.smooth.of_le (by simp)), Pi.sub_apply]
  exact norm_sub_le _ _

namespace VelocityPartition

variable {k : Kernel} {d S t u : ℝ} {f : Gas}

/-- Membership of each localised time slice in the exact phase Sobolev space. -/
theorem localized_sobolev (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (n : ℕ) (ht : t ∈ Icc (0:ℝ) S) :
    IntegrablePhaseSobolev (sobolevIndex k) (localized f n t) := by
  have hpre := preFocus hf hd hs
  have hp := (localized_mass hf hd hs hS hT ht n).1
  have hm := (localized_smooth hpre hT ht n).continuous.measurable
  obtain ⟨_,_,h⟩ := field_critical hf hd hs hS hT
  refine ⟨hp,?_,(phase_energy_iff hm.complex_ofReal hp.ofReal _).mpr (h n t ht).1⟩
  have h₂ := field_memLp hpre hT ht n
  have h₁ := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  rw [memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable]
  simp only [field,Complex.norm_real] at h₁
  exact (WithLp.volume_preserving_toLp Vel Vel).integrable_comp_of_integrable h₁

/-- L¹ continuity of a fixed dyadic piece by its Gaussian majorant.
The estimate is in Euclidean coordinates for use with Plancherel. -/
theorem field_mass_continuous (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : S < 1)
    (n : ℕ) (ht : t ∈ Icc (0:ℝ) S) :
    Tendsto (fun u => ∫ z, ‖(field f n u - field f n t) z‖) (𝓝[Icc 0 S] t) (𝓝 0) := by
  have hpre := preFocus hf hd hs
  obtain ⟨A,hA,h⟩ := localized_majorant hpre hT 0 n
  have hB := (WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable hA
  have h₁ (u : ℝ) (hu : u ∈ Icc 0 S) (z : EuclideanPhase) : ‖field f n u z‖ ≤ A z.ofLp := by
    simpa only [field, Complex.norm_real,norm_iteratedFDeriv_zero] using h u hu z.ofLp
  have hc (z : EuclideanPhase) : ContinuousOn (fun u => field f n u z) (Icc 0 S) := by
    have hc : ContinuousOn (fun u => f u z.ofLp.1 z.ofLp.2) (Icc 0 S) :=
      (hf.continuousOn hd hs).comp (f := fun u => (u,z.ofLp))
        (by fun_prop) (fun _ hu => ⟨hu.1,hu.2.trans (by linarith)⟩)
    exact Complex.continuous_ofReal.comp_continuousOn (hc.const_mul _)
  have hh : Tendsto (fun u => ∫ z, ‖(field f n u - field f n t) z‖)
      (𝓝[Icc 0 S] t) (𝓝 (∫ _z : EuclideanPhase, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hB.add hB)
      (ae_of_all _ fun z => ?_)
    · filter_upwards [eventually_mem_nhdsWithin] with u hu
      exact ((field_regular hpre hT hu n).integrable.sub
        (field_regular hpre hT ht n).integrable).norm.aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with u hu
      exact ae_of_all _ fun z => (norm_norm _).le.trans
        ((norm_sub_le _ _).trans (add_le_add (h₁ u hu z) (h₁ t ht z)))
    · simpa only [Pi.sub_apply,sub_self,norm_zero] using
        ((hc z t ht).tendsto.sub_const (field f n t z)).norm
  simpa only [integral_zero] using hh

/-- For fixed radius, the full critical phase norm squared of a time
difference is bounded by its L¹ norm times a common constant. -/
theorem field_difference_bound (hf : PreFocus k d f) (hT : S < 1) (n : ℕ) :
    ∃ M : ℝ, ∀ u ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
    (∫ ξ, energy (sobolevIndex k) (field f n u - field f n t) ξ) ≤
      (∫ z, ‖(field f n u - field f n t) z‖) * M := by
  obtain ⟨C,_,h⟩ := field_derivatives hf hT 8
  let A := C * (scalarProfile k (R n) * radialWidth k (R n) ^ 8)
  let b := stdOrthonormalBasis ℝ EuclideanPhase
  let M := (1 + Helmholtz.factor * (Module.finrank ℝ EuclideanPhase : ℝ)) ^ 4 * (A + A)
  refine ⟨M,fun u hu t ht => ?_⟩
  let F := field f n u - field f n t
  have hF : RegularField F := (field_regular hf hT hu n).sub (field_regular hf hT ht n)
  have hM (z : EuclideanPhase) : ‖power b 4 F z‖ ≤ M := by
    refine power_bound b hF.smooth 4 z fun i hi => ?_
    unfold F
    rw [iteratedFDeriv_sub ((field_smooth hf hT hu n).of_le (by simp))
      ((field_smooth hf hT ht n).of_le (by simp)), Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (h n u hu z i hi) (h n t ht z i hi))
  obtain ⟨hi,hb⟩ := integer_bound b hF 4
    ((field_memLp hf hT hu n).sub (field_memLp hf hT ht n)) hM
  refine le_trans ?_ hb
  apply integral_mono_of_nonneg (ae_of_all _ (energy_nonneg _ _)) hi
  refine ae_of_all _ fun ξ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← Real.rpow_natCast _ 4]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
    (by norm_num; linarith only [(sobolev_index_bounds k).2])

/-- Time continuity of each piece in H^s* by bounded-velocity Gaussian
domination and the preceding integer estimate. -/
theorem localized_continuous (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (n : ℕ) : PhaseContinuousOn (sobolevIndex k) (localized f n) (Icc 0 S) := by
  have h₁ {t : ℝ} (ht : t ∈ Icc 0 S) := localized_sobolev hf hd hs hS hT n ht
  refine ⟨fun _ ht => h₁ ht,fun t ht => ?_⟩
  have hpre := preFocus hf hd hs
  have hm (u : ℝ) (hu : u ∈ Icc 0 S) := (localized_smooth hpre hT hu n).continuous.measurable
  obtain ⟨M,h⟩ := field_difference_bound hpre hT n
  have hlim := (field_mass_continuous hf hd hs hT n ht).mul_const M
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun _ =>
      integral_nonneg fun _ => mul_nonneg (phaseWeight_nonneg _ _) (sq_nonneg _)
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  let g := localized f n u - localized f n t
  have he := phase_energy_eq ((hm u hu).sub (hm t ht)).complex_ofReal
    ((h₁ hu).1.sub (h₁ ht).1).ofReal (sobolevIndex k)
  have heq (p : Phase) := realPhaseFourier_sub (hm u hu) (hm t ht) (h₁ hu).1 (h₁ ht).1 p
  unfold realPhaseFourier at heq
  simp_rw [heq] at he
  refine he.le.trans ?_
  have hG : (fun w : EuclideanPhase => (g w.ofLp : ℂ)) = field f n u - field f n t := by
    funext w
    simp only [field, g, Pi.sub_apply, Complex.ofReal_sub]
  rw [show (fun w : EuclideanPhase => ((localized f n u - localized f n t) w.ofLp : ℂ))
    = field f n u - field f n t from hG]
  exact h u hu t ht

end VelocityPartition
end BoltzmannSoft
