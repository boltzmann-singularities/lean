module

public import Boltzmann.Construction.Compression
public import Boltzmann.Geometry.PrincipalSample

/-!
# The segment increment is controlled by the packet dissipation

Section 4, (4.8) `eq:cross`. The angular rescaling controls the square of every
intermediate increment. Its cost K/a can be integrated after taking the square
root, uniformly in the regularisation.

Main declarations
* `exists_compression`
* `Compression.integral`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Geometry Fixed Principal

variable {p γ s : ℝ} {A : AngularLaw s true} {ι : Type*} [Fintype ι]

/-- A choice of common angular interval and rescaling bound. -/
structure Compression (A : AngularLaw s true) (d K : ℝ) : Prop where
  /-- The angular interval has positive length. -/
  angle : d ∈ Ioc (0 : ℝ) 1
  /-- The constant in the measure comparison is positive. -/
  pos : 0 < K
  /-- Rescaling puts the measure under the small-jump measure. -/
  map_le : ∀ n : ℕ, ∀ δ : ℝ, δ ≤ 1/16 → ∀ x v, ∀ a ∈ Ioc (0 : ℝ) 1,
    Measure.map (compress a) ((sampleLaw (A.μn n)).restrict (crossSamples δ d x v)) ≤
      ENNReal.ofReal (K/a) • (sampleLaw (A.μn n)).restrict (smallSamples (1/16) x v)

/-- All the admissible noncutoff laws have a uniform compression bound. -/
theorem exists_compression (A : AngularLaw s true) : ∃ d K, Compression A d K := by
  obtain ⟨d, hd, K, hK, h⟩ := cross_rescaling A
  exact ⟨d,K,hd,hK,h⟩

/-- Scale an arbitrary intermediate increment by C and integrate its square
against the regularised loss rate. -/
theorem Compression.integral {d K δ C F D a : ℝ} {x v : Vel} {n : ℕ}
    {f : Vel → ℝ} {G : ι → Vel → ℝ}
    (h : Compression A d K) (hp : Parameters p γ s true)
    (hn : 0 < n) (hδ : δ ≤ 1/16) (ha : a ∈ Ioc (0 : ℝ) 1)
    (hf : Tail p F f) (hm : Measurable f) (h₀ : ∀ z, 0 ≤ f z)
    (hG : ∀ i, Continuous (G i)) (hD : ∀ w, ‖pack G w‖ ≤ D) :
    IntegralBound (fun u => f (v + u.1) * radialApprox γ n ‖u.1‖ *
      (C * ‖pack G (v + a • offset u) - pack G v‖) ^ 2)
      ((C^2*K)/a * dissipation γ (A.μn n) n f G x v)
      ((sampleLaw (A.μn n)).restrict (crossSamples δ d x v)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨J,_,hb⟩ := radialWord_control_fixed hp.γ_gt hp.γ_le 0 hn'
  change RadialControl (radialApprox γ n) (min γ 0) J at hb
  have hi := gainRate_integral (A.ae_mem_n n) (by linarith [hp.p_gt] : 3 < p)
    (lt_min hp.γ_gt (by norm_num)) (min_le_right _ _) hb hf hm v
  let H := dissipative (radialApprox γ n) f G v
  have hH : Integrable H (sampleLaw (A.μn n)) :=
    dissipative_integrable hb.measurable hm hG hD hi.integrable
      (loss_le_gain hp.γ_gt hn' h₀ v)
  have hmH : Measurable H := by
    have h₁ := hb.measurable
    have h₂ := (continuous_pack hG).measurable
    have h₃ := measurable_offset
    unfold H dissipative lossRate
    fun_prop
  have hge : ∀ u, 0 ≤ H u := fun u => mul_nonneg (loss_le_gain hp.γ_gt hn' h₀ v u).1
    (sq_nonneg _)
  have hle := h.map_le n δ hδ x v a ha
  have hI : Integrable H (ENNReal.ofReal (K/a) •
      (sampleLaw (A.μn n)).restrict (smallSamples (1/16) x v)) :=
    hH.restrict.smul_measure ENNReal.ofReal_ne_top
  have hJ := hI.mono_measure hle
  have hC : IntegralBound (H ∘ compress a) (K/a * dissipation γ (A.μn n) n f G x v)
      ((sampleLaw (A.μn n)).restrict (crossSamples δ d x v)) := by
    refine ⟨hJ.comp_measurable (measurable_compress a), ?_⟩
    have hz := integral_mono_measure hle (Filter.Eventually.of_forall hge) hI
    rw [integral_map (measurable_compress a).aemeasurable hmH.aestronglyMeasurable,
      integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg h.pos.le ha.1.le),
      smul_eq_mul] at hz
    exact hz
  convert hC.const_mul (sq_nonneg C) using 1
  · funext u
    simp only [Function.comp_apply, H, dissipative, lossRate, offset_compress]
    change _ = C ^ 2 * (f (v + u.1) * radialApprox γ n ‖u.1‖ * _)
    ring
  · ring

end Boltzmann
