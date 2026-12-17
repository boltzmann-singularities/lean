module

public import Boltzmann.Passage.Domination

/-!
# Convergence of collision integrals away from the focus

Section 5 takes two limits with the same integrable product majorant.
First the regularised solutions converge at fixed time. Then the time
variable varies along a characteristic in the limiting solution. In
both cases only pointwise convergence of the values on velocity space
is used after the uniform second derivative bound supplies cancellation.

Section 5 (`sec:limit`). See `Passage.tendsto_collision` and `Passage.tendsto_regularized`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Passage
open MeasureTheory Filter Topology Set

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p γ s K A M : ℝ}
  {N : Bool} {a : ι → ℝ → ℝ} {g : ι → Vel → ℝ} {f : Vel → ℝ} {v : Vel}

private theorem tendsto_circle (hg : ∀ᶠ i in l, Outside p A M v (g i))
    (hf : ∀ w, Tendsto (fun i => g i w) l (𝓝 (f w))) (e : Vel) (b : ℝ) :
    Tendsto (fun i => ∫ ω, g i (v + b • ω) ∂azimuth e) l
      (𝓝 (∫ ω, f (v + b • ω) ∂azimuth e)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrable_const _) (ae_of_all _ fun _ => hf _)
  · filter_upwards [hg] with i hi using
      (hi.measurable.comp (show Measurable (fun ω : Vel => v + b • ω) by
        fun_prop)).aestronglyMeasurable
  · filter_upwards [hg] with i hi using ae_of_all _ fun _ => hi.bound _

/-- Convergence after angular cancellation, at a given partner and angle. -/
theorem tendsto_slice (hg : ∀ᶠ i in l, Outside p A M v (g i))
    (hf : ∀ w, Tendsto (fun i => g i w) l (𝓝 (f w)))
    (ha : ∀ r, Tendsto (fun i => a i r) l (𝓝 (r ^ γ))) (z : Vel × ℝ) :
    Tendsto (fun i => carlemanSlice (a i) (g i) (g i) v z) l
      (𝓝 (carlemanSlice (fun r => r ^ γ) f f v z)) := by
  let r := ‖z.1 - v‖
  exact (hf z.1).mul ((((ha (r * stretch z.2)).const_mul (stretch z.2 ^ 3)).mul
    (tendsto_circle hg hf (z.1 - v) (r * z.2))).sub ((ha r).mul (hf v)))

private theorem slice_dominated (L : AngularLaw s N) (hK : 0 ≤ K)
    {d a : ℝ → ℝ} (ha : Radial γ K a) (hg : Outside p A M v f)
    (hb : ∀ ρ, |d ρ| ≤ 1) :
    ∀ᵐ z ∂volume.prod L.μ,
      ‖d z.2 * carlemanSlice a f f v z‖ ≤ majorant p γ K A M v z := by
  let : SFinite L.μ := Fast.angular_sFinite L
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae L.ae_mem] with z hz
  rw [norm_mul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (hg.le_majorant ha hK z.1 hz)

/-- A single limit theorem for regularisation and time continuity. -/
theorem tendsto_weighted (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hK : 0 ≤ K) (hR : Radial γ K (fun r => r ^ γ))
    (ha : ∀ᶠ i in l, Radial γ K (a i)) (hg : ∀ᶠ i in l, Outside p A M v (g i))
    (hO : Outside p A M v f) (hf : ∀ w, Tendsto (fun i => g i w) l (𝓝 (f w)))
    (hr : ∀ r, Tendsto (fun i => a i r) l (𝓝 (r ^ γ))) {d : ι → ℝ → ℝ}
    (hm : ∀ i, Measurable (d i)) (hb : ∀ i ρ, |d i ρ| ≤ 1)
    (hd : ∀ ρ ∈ Ioc (0 : ℝ) 1, Tendsto (fun i => d i ρ) l (𝓝 1)) :
    Tendsto (fun i => ∫ z : Vel, ∫ ρ,
      d i ρ * carlemanSlice (a i) (g i) (g i) v (z,ρ) ∂L.μ) l
      (𝓝 (collision γ L.μ f f v)) := by
  let : SFinite L.μ := Fast.angular_sFinite L
  let F := fun i (z : Vel × ℝ) => d i z.2 * carlemanSlice (a i) (g i) (g i) v z
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) (volume.prod L.μ) := by
    filter_upwards [ha,hg] with i hi hu
    exact ((hm i |>.comp measurable_snd).mul
      (measurable_slice hi.measurable hu.measurable hu.measurable v)).aestronglyMeasurable
  have hdom : ∀ᶠ i in l, ∀ᵐ z ∂volume.prod L.μ, ‖F i z‖ ≤ majorant p γ K A M v z := by
    filter_upwards [ha,hg] with i hi hu using slice_dominated L hK hi hu (hb i)
  have hlim : ∀ᵐ z ∂volume.prod L.μ, Tendsto (fun i => F i z) l
      (𝓝 (carlemanSlice (fun r => r ^ γ) f f v z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae L.ae_mem] with z hz
    simpa only [one_mul] using (hd _ hz).mul (tendsto_slice hg hf hr z)
  have hI := integrable_majorant hp L K A M v
  rw [← carleman_power, carleman_eq_prod (hO.integrable hp L hR hK)]
  refine (tendsto_integral_filter_of_dominated_convergence _ hmeas hdom hI hlim).congr' ?_
  filter_upwards [hmeas,hdom] with i hi hu
  exact integral_prod (F i) (hI.mono' hi hu)

/-- Continuity with the limiting measure and radial factor fixed. -/
theorem tendsto_collision (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hg : ∀ᶠ i in l, Outside p A M v (g i)) (hO : Outside p A M v f)
    (hf : ∀ w, Tendsto (fun i => g i w) l (𝓝 (f w))) :
    Tendsto (fun i => collision γ L.μ (g i) (g i) v) l (𝓝 (collision γ L.μ f f v)) := by
  obtain ⟨K,hK,hR,_⟩ := common_radial hp.γ_le
  have h := tendsto_weighted (d := fun _ _ => 1) (a := fun _ r => r ^ γ) hp L hK.le hR
    (Eventually.of_forall fun _ => hR) hg hO hf (fun _ => tendsto_const_nhds)
    (fun _ => measurable_const) (by simp) (fun _ _ => tendsto_const_nhds)
  simpa only [one_mul, ← carleman_eq_slice, carleman_power] using h

private def damp (s : ℝ) (N : Bool) (n : ℕ) (ρ : ℝ) : ℝ :=
  if N then (ENNReal.ofReal (AngularLaw.damping s n ρ)).toReal else 1

private theorem measurable_damp (s : ℝ) (N : Bool) (n : ℕ) : Measurable (damp s N n) := by
  cases N
  · exact measurable_const
  · exact (AngularLaw.measurable_damping s n).ennreal_ofReal.ennreal_toReal

private theorem damp_bound (s : ℝ) (N : Bool) (n : ℕ) (ρ : ℝ) : |damp s N n ρ| ≤ 1 := by
  unfold damp
  split
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  simp

omit [l.IsCountablyGenerated] in
private theorem damp_limit (hs : 0 ≤ s) (N : Bool) {n : ι → ℕ} (hn : Tendsto n l atTop)
    (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun i => damp s N (n i) ρ) l (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hn.eventually (AngularLaw.eventually_damping_eq_one hs hρ.1)] with i hi
  simp [damp,hi]

private theorem angular_integral (L : AngularLaw s N) (n : ℕ) (F : ℝ → ℝ) :
    (∫ ρ, damp s N n ρ * F ρ ∂L.μ) = ∫ ρ, F ρ ∂L.μn n := by
  cases N
  · simp [AngularLaw.μn,damp]
  simp only [AngularLaw.μn, ite_true, damp, integral_withDensity_eq_integral_toReal_smul
    (AngularLaw.measurable_damping s n).ennreal_ofReal (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top), smul_eq_mul]

/-- Simultaneous removal of the radial and angular regularisations, with
a varying density and any cofinal sequence of indices. -/
theorem tendsto_regularized (hp : Parameters p γ s N) (L : AngularLaw s N)
    {n : ι → ℕ} (hn : Tendsto n l atTop)
    (hg : ∀ᶠ i in l, Outside p A M v (g i)) (hO : Outside p A M v f)
    (hf : ∀ w, Tendsto (fun i => g i w) l (𝓝 (f w))) :
    Tendsto (fun i => carleman (radialApprox γ (n i)) (L.μn (n i)) (g i) (g i) v)
      l (𝓝 (collision γ L.μ f f v)) := by
  obtain ⟨K, hK, hR, hK'⟩ := common_radial hp.γ_le
  have hn' : ∀ᶠ i in l, Radial γ K (radialApprox γ (n i)) := by
    filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℕ))] with i hi
    exact hK' _ (by exact_mod_cast hi)
  have h := tendsto_weighted (a := fun i => radialApprox γ (n i))
    (d := fun i => damp s N (n i)) hp L hK.le hR hn' hg hO hf
    (fun r => (tendsto_radialApprox γ r).comp hn) (fun _ => measurable_damp _ _ _)
    (fun _ => damp_bound _ _ _) (damp_limit hp.s_nonneg N hn)
  apply h.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [carleman_eq_slice]
  exact integral_congr_ae (ae_of_all _ fun z => angular_integral L _
    (fun ρ => carlemanSlice (radialApprox γ (n i)) (g i) (g i) v (z,ρ)))

end Boltzmann.Passage
