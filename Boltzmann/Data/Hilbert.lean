module

public import Boltzmann.Data.Fourier
public import Boltzmann.Data.SobolevWeight
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hilbert space realisation of the phase Sobolev norm

For Theorem 1 (`theo:main` (ii)) and Corollary 5 (`sec:consequences`),
the square root of the Fourier weight sends each density of finite
mass in our Sobolev class to a vector in Mathlib's complex L².
The equivalences `memSobolev_iff` and `continuousSobolev_iff` express
membership and norm continuity in these terms. In particular
`MemSobolev.integrable_distance` proves absolute convergence of each
squared distance integral, and `MemSobolev.dist_eq_phaseNorm` identifies
the norm of the difference with the Hilbert space distance.

For the Euclidean product, `phaseTransform_eq_L2_fourier` proves
agreement with Mathlib's Plancherel isometry using compact smooth
tests and the distributional Fourier transform. Hence
`MemSobolev.coe_euclideanL2` identifies the usual weighted L² vector,
`ContinuousSobolev.continuous_euclideanL2` proves its continuity and
`MemSobolev.phaseNorm_eq_zero_iff` proves separation up to null sets.
The final equivalences `memSobolev_iff_plancherel` and
`continuousSobolev_iff_plancherel` use only Mathlib's L² Fourier
transform for the frequency side of the criterion.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Topology

/-- The Fourier transform multiplied by the square root of the weight
in the squared Sobolev norm. -/
def weightedTransform (a : ℝ) (g : Vel × Vel → ℝ) (p : Vel × Vel) : ℂ :=
  Real.sqrt (normWeight a p) • phaseTransform g p

variable {a : ℝ} {g h : Vel × Vel → ℝ}

/-- For an integrable density the weighted transform is continuous,
even if the weight is unbounded. -/
theorem continuous_weightedTransform (a : ℝ) (hg : Integrable g) :
    Continuous (weightedTransform a g) := by
  have hw : Continuous (normWeight a) := by
    unfold normWeight
    apply Continuous.rpow_const (by fun_prop)
    intro p
    exact Or.inl (by positivity)
  exact hw.sqrt.smul (continuous_phaseTransform hg)

/-- Pointwise equality of the squared Fourier amplitudes. -/
theorem norm_weightedTransform_sq (a : ℝ) (g : Vel × Vel → ℝ) (p : Vel × Vel) :
    ‖weightedTransform a g p‖ ^ 2 = normWeight a p * ‖phaseTransform g p‖ ^ 2 := by
  rw [weightedTransform, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (normWeight_nonneg _ _)]

/-- The Fourier formula for Sobolev membership is equivalent to
square integrability of the weighted transform on the L¹ ∩ L² domain. -/
theorem memSobolev_iff : MemSobolev a g ↔
    Integrable g ∧ MemLp g 2 ∧ MemLp (weightedTransform a g) 2 := by
  unfold MemSobolev
  refine and_congr_right fun hg => and_congr_right fun _ => ?_
  rw [memLp_two_iff_integrable_sq_norm (continuous_weightedTransform a hg).aestronglyMeasurable]
  simp only [norm_weightedTransform_sq]

/-- The six-dimensional Fourier integral is additive on integrable differences. -/
theorem phaseTransform_sub (hg : Integrable g) (hh : Integrable h) :
    phaseTransform (g - h) = phaseTransform g - phaseTransform h := by
  rw [phaseTransform_eq_fourierIntegral (hg.sub hh), phaseTransform_eq_fourierIntegral hg,
    phaseTransform_eq_fourierIntegral hh]
  funext p
  have hi (u : Vel × Vel → ℝ) (hu : Integrable u) :
      Integrable (fun z => Real.fourierChar (-phasePair z p) • (u z : ℂ)) :=
    (Real.fourierIntegral_convergent_iff' phasePair p).mpr hu.ofReal
  change (∫ z, Real.fourierChar (-phasePair z p) • ((g z - h z : ℝ) : ℂ)) =
    (∫ z, Real.fourierChar (-phasePair z p) • (g z : ℂ)) -
      ∫ z, Real.fourierChar (-phasePair z p) • (h z : ℂ)
  rw [← integral_sub (hi g hg) (hi h hh)]
  simp only [Complex.ofReal_sub, smul_sub]

/-- The multiplier and Fourier integral both commute with subtraction. -/
theorem weightedTransform_sub (a : ℝ) (hg : Integrable g) (hh : Integrable h) :
    weightedTransform a (g - h) = weightedTransform a g - weightedTransform a h := by
  funext p
  simp only [weightedTransform, phaseTransform_sub hg hh, Pi.sub_apply, smul_sub]

namespace MemSobolev

/-- Each member gives a genuine equivalence class in complex L². -/
def toL2 (hg : MemSobolev a g) : Lp ℂ 2 (volume : Measure (Vel × Vel)) :=
  (memSobolev_iff.mp hg).2.2.toLp (weightedTransform a g)

/-- The representative agrees almost everywhere with the weighted transform. -/
theorem coe_toL2 (hg : MemSobolev a g) :
    ⇑hg.toL2 =ᵐ[volume] weightedTransform a g :=
  (memSobolev_iff.mp hg).2.2.coeFn_toLp

/-- The integral defining `phaseNorm` gives exactly the norm in complex L². -/
theorem norm_toL2 (hg : MemSobolev a g) : ‖hg.toL2‖ = phaseNorm a g := by
  have hsq : ‖hg.toL2‖ ^ 2 = ∫ p, normWeight a p * ‖phaseTransform g p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coe_toL2] with p hp
    rw [real_inner_self_eq_norm_sq, hp, norm_weightedTransform_sq]
  rw [phaseNorm, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The finite-mass Sobolev domain is closed under differences. -/
theorem sub (hg : MemSobolev a g) (hh : MemSobolev a h) : MemSobolev a (g - h) := by
  refine memSobolev_iff.mpr ⟨hg.1.sub hh.1, hg.2.1.sub hh.2.1, ?_⟩
  rw [weightedTransform_sub a hg.1 hh.1]
  exact (memSobolev_iff.mp hg).2.2.sub (memSobolev_iff.mp hh).2.2

/-- Taking the difference of two profiles induces the L² difference. -/
theorem toL2_sub (hg : MemSobolev a g) (hh : MemSobolev a h) :
    (hg.sub hh).toL2 = hg.toL2 - hh.toL2 := by
  apply Lp.ext
  refine (hg.sub hh).coe_toL2.trans ?_
  rw [weightedTransform_sub a hg.1 hh.1]
  exact (hg.coe_toL2.symm.sub hh.coe_toL2.symm).trans (Lp.coeFn_sub _ _).symm

/-- Absolute convergence of the squared distance integral in `ContinuousSobolev`. -/
theorem integrable_distance (hg : MemSobolev a g) (hh : MemSobolev a h) :
    Integrable (fun p => normWeight a p * ‖phaseTransform g p - phaseTransform h p‖ ^ 2) := by
  simpa only [phaseTransform_sub hg.1 hh.1, Pi.sub_apply] using (hg.sub hh).2.2

/-- The norm of the difference equals the Hilbert space distance. -/
theorem dist_eq_phaseNorm (hg : MemSobolev a g) (hh : MemSobolev a h) :
    dist hg.toL2 hh.toL2 = phaseNorm a (g - h) := by
  rw [dist_eq_norm, ← hg.toL2_sub hh, norm_toL2]

/-- The distance squared is exactly the integral used for convergence in time. -/
theorem dist_sq (hg : MemSobolev a g) (hh : MemSobolev a h) :
    dist hg.toL2 hh.toL2 ^ 2 =
      ∫ p, normWeight a p * ‖phaseTransform g p - phaseTransform h p‖ ^ 2 := by
  rw [hg.dist_eq_phaseNorm hh, phaseNorm, phaseTransform_sub hg.1 hh.1, Real.sq_sqrt]
  rfl
  exact integral_nonneg fun p => mul_nonneg (normWeight_nonneg a p) (sq_nonneg _)

end MemSobolev

/-- Membership is equivalent to existence of a complex L² vector
representing the weighted transform, with precisely the stated norm. -/
theorem memSobolev_iff_exists_L2 : MemSobolev a g ↔
    Integrable g ∧ MemLp g 2 ∧
      ∃ F : Lp ℂ 2 (volume : Measure (Vel × Vel)),
        ⇑F =ᵐ[volume] weightedTransform a g ∧ ‖F‖ = phaseNorm a g := by
  constructor
  · intro hg
    exact ⟨hg.1, hg.2.1, hg.toL2, hg.coe_toL2, hg.norm_toL2⟩
  · rintro ⟨hg, h₂, F, hF, _⟩
    exact memSobolev_iff.mpr ⟨hg, h₂, (memLp_congr_ae hF).mp (Lp.memLp F)⟩

variable {f : Gas}

/-- A family is continuous in the phase Sobolev norm exactly when
its weighted transforms have a norm-continuous realisation in L²,
with L¹ ∩ L² physical profiles at every time on the slab. -/
theorem continuousSobolev_iff : ContinuousSobolev a f ↔
    ∃ F : ℝ → Lp ℂ 2 (volume : Measure (Vel × Vel)), ContinuousOn F (Icc 0 2) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, Integrable (fun z : Vel × Vel => f t z.1 z.2) ∧
        MemLp (fun z : Vel × Vel => f t z.1 z.2) 2 ∧
        ⇑(F t) =ᵐ[volume] weightedTransform a (fun z => f t z.1 z.2) := by
  constructor
  · intro hf
    let F (t : ℝ) := if ht : t ∈ Icc (0 : ℝ) 2 then (hf.1 t ht).toL2 else 0
    have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : F t = (hf.1 t ht).toL2 := dite_eq_left ht
    refine ⟨F, ?_, fun t ht => ⟨(hf.1 t ht).1, (hf.1 t ht).2.1, ?_⟩⟩
    · intro t ht
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hlim := (hf.2 t ht).sqrt
      rw [Real.sqrt_zero] at hlim
      apply hlim.congr'
      filter_upwards [eventually_mem_nhdsWithin] with u hu
      rw [hF u hu, hF t ht, ← (hf.1 u hu).dist_sq (hf.1 t ht), Real.sqrt_sq dist_nonneg]
    · rw [hF t ht]
      exact (hf.1 t ht).coe_toL2
  · rintro ⟨F, hF, hrep⟩
    have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
        MemSobolev a (fun z => f t z.1 z.2) :=
      memSobolev_iff.mpr ⟨(hrep t ht).1, (hrep t ht).2.1,
        (memLp_congr_ae (hrep t ht).2.2).mp (Lp.memLp (F t))⟩
    have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : F t = (hm t ht).toL2 :=
      Lp.ext ((hrep t ht).2.2.trans (hm t ht).coe_toL2.symm)
    refine ⟨hm, fun t ht => ?_⟩
    have hlim := (tendsto_iff_dist_tendsto_zero.mp (hF t ht)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hlim
    apply hlim.congr'
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    rw [he u hu, he t ht, (hm u hu).dist_sq (hm t ht)]

/-- The canonical L²-valued curve on the compact time interval is continuous. -/
theorem ContinuousSobolev.continuous_toL2 (hf : ContinuousSobolev a f) :
    Continuous (fun t : Icc (0 : ℝ) 2 => (hf.1 t t.property).toL2) := by
  obtain ⟨F, hF, hrep⟩ := continuousSobolev_iff.mp hf
  apply (continuousOn_iff_continuous_domRestrict.mp hF).congr
  intro t
  exact Lp.ext ((hrep t t.property).2.2.trans (hf.1 t t.property).coe_toL2.symm)

/-- In particular the ordinary real-valued Sobolev norm varies continuously. -/
theorem ContinuousSobolev.continuousOn_phaseNorm (hf : ContinuousSobolev a f) :
    ContinuousOn (fun t => phaseNorm a (fun z => f t z.1 z.2)) (Icc 0 2) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hf.continuous_toL2.norm.congr (fun t => (hf.1 t t.property).norm_toL2)

open scoped FourierTransform SchwartzMap ContDiff

private theorem fourier_L2_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {g : E → ℂ} (hg : Integrable g) (h₂ : MemLp g 2) :
    ⇑(𝓕 (h₂.toLp g) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕 g := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := innerₗ E) continuous_inner hg
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h₂.toLp g))).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro φ hs hK
  have hφ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hK.comp_left rfl
  let ψ := hφ.toSchwartzMap (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) by fun_prop)
  calc
    _ = (Lp.toTemperedDistribution (𝓕 (h₂.toLp g))) ψ := by
      rw [Lp.toTemperedDistribution_apply]
      simp only [Complex.real_smul]
      rfl
    _ = ∫ x, 𝓕 ψ x • g x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, ψ x • 𝓕 g x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ E) Real.continuous_fourierChar continuous_inner ψ.integrable hg
    _ = _ := by
      simp only [Complex.real_smul]
      rfl

/-- The complex density on phase space with its Euclidean product norm. -/
def euclideanProfile (g : Vel × Vel → ℝ) (z : WithLp 2 (Vel × Vel)) : ℂ := g z.ofLp

/-- Agreement with the ordinary six-dimensional Fourier integral, pointwise. -/
theorem euclidean_fourier (hg : Integrable g) :
    𝓕 (euclideanProfile g) = phaseTransform g ∘ WithLp.ofLp := by
  funext p
  rw [Real.fourier_eq, phaseTransform_eq_fourierIntegral hg]
  have hm := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Vel Vel
  simpa only [WithLp.prod_inner_apply, euclideanProfile] using!
    hm.integral_comp' (fun z => Real.fourierChar (-phasePair z p.ofLp) • (g z : ℂ))

/-- Euclidean coordinates preserve square integrability. -/
theorem memLp_euclideanProfile (hg : MemLp g 2) : MemLp (euclideanProfile g) 2 :=
  (hg.ofReal (K := ℂ)).comp_measurePreserving (WithLp.volume_preserving_ofLp Vel Vel)

/-- The original physical profile in complex L² on Euclidean phase space. -/
def physicalL2 (h₂ : MemLp g 2) : Lp ℂ 2 (volume : Measure (WithLp 2 (Vel × Vel))) :=
  (memLp_euclideanProfile h₂).toLp (euclideanProfile g)

/-- Agreement with Mathlib's Plancherel isometry, almost everywhere. -/
theorem phaseTransform_eq_L2_fourier (hg : Integrable g) (h₂ : MemLp g 2) :
    ⇑(𝓕 (physicalL2 h₂) : Lp ℂ 2 (volume : Measure (WithLp 2 (Vel × Vel)))) =ᵐ[volume]
      phaseTransform g ∘ WithLp.ofLp := by
  rw [← euclidean_fourier hg]
  apply fourier_L2_ae
  have hm := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Vel Vel
  exact (hm.integrable_comp_emb (MeasurableEquiv.toLp 2 (Vel × Vel)).symm.measurableEmbedding).mpr
    (show Integrable (fun z => (g z : ℂ)) from hg.ofReal)

/-- The Mathlib L² Fourier transform with the Sobolev multiplier of order a,
using Euclidean coordinates on phase space. -/
def weightedPlancherel (a : ℝ) (h₂ : MemLp g 2) (p : WithLp 2 (Vel × Vel)) : ℂ :=
  Real.sqrt ((1 + ‖p‖ ^ 2) ^ a) • 𝓕 (physicalL2 h₂) p

private theorem weighted_of_euclidean (hg : Integrable g) (h₂ : MemLp g 2)
    (G : Lp ℂ 2 (volume : Measure (WithLp 2 (Vel × Vel))))
    (hG : ⇑G =ᵐ[volume] weightedPlancherel a h₂) :
    ⇑(Lp.compMeasurePreserving _ (WithLp.volume_preserving_toLp Vel Vel) G) =ᵐ[volume]
      weightedTransform a g := by
  have hm := WithLp.volume_preserving_toLp Vel Vel
  apply (Lp.coeFn_compMeasurePreserving G hm).trans
  apply hm.quasiMeasurePreserving.ae_eq_comp (g₂ := weightedTransform a g ∘ WithLp.ofLp)
  apply hG.trans
  filter_upwards [phaseTransform_eq_L2_fourier hg h₂] with p hp
  rw [weightedPlancherel, hp, WithLp.prod_norm_sq_eq_of_L2, ← add_assoc]
  rfl

private theorem euclidean_of_weighted (hg : Integrable g) (h₂ : MemLp g 2)
    (G : Lp ℂ 2 (volume : Measure (Vel × Vel)))
    (hG : ⇑G =ᵐ[volume] weightedTransform a g) :
    ⇑(Lp.compMeasurePreserving _ (WithLp.volume_preserving_ofLp Vel Vel) G) =ᵐ[volume]
      weightedPlancherel a h₂ := by
  have hm := WithLp.volume_preserving_ofLp Vel Vel
  refine (Lp.coeFn_compMeasurePreserving G hm).trans
    ((hm.quasiMeasurePreserving.ae_eq_comp hG).trans ?_)
  filter_upwards [phaseTransform_eq_L2_fourier hg h₂] with p hp
  rw [weightedPlancherel, hp, WithLp.prod_norm_sq_eq_of_L2, ← add_assoc]
  rfl

namespace MemSobolev

/-- The same L² vector in Euclidean coordinates. -/
def euclideanL2 (hg : MemSobolev a g) : Lp ℂ 2 (volume : Measure (WithLp 2 (Vel × Vel))) :=
  Lp.compMeasurePreserving _ (WithLp.volume_preserving_ofLp Vel Vel) hg.toL2

/-- The represented vector is precisely the Euclidean L² Fourier transform
multiplied by the usual positive multiplier of order a. -/
theorem coe_euclideanL2 (hg : MemSobolev a g) :
    ⇑hg.euclideanL2 =ᵐ[volume] fun p =>
      Real.sqrt ((1 + ‖p‖ ^ 2) ^ a) • 𝓕 (physicalL2 hg.2.1) p := by
  exact euclidean_of_weighted hg.1 hg.2.1 hg.toL2 hg.coe_toL2

/-- The phase norm is unchanged by using the Euclidean product. -/
theorem norm_euclideanL2 (hg : MemSobolev a g) : ‖hg.euclideanL2‖ = phaseNorm a g :=
  (Lp.norm_compMeasurePreserving hg.toL2 (WithLp.volume_preserving_ofLp Vel Vel)).trans
    hg.norm_toL2

/-- At order zero the norm is the physical L² norm by Plancherel. -/
theorem phaseNorm_zero (hg : MemSobolev 0 g) : phaseNorm 0 g = ‖physicalL2 hg.2.1‖ := by
  have he : hg.euclideanL2 = 𝓕 (physicalL2 hg.2.1) := by
    apply Lp.ext
    simpa using hg.coe_euclideanL2
  rw [← hg.norm_euclideanL2, he, Lp.norm_fourier_eq]

/-- No nonzero L² class has zero phase norm, at any real order. -/
theorem phaseNorm_eq_zero_iff (hg : MemSobolev a g) :
    phaseNorm a g = 0 ↔ g =ᵐ[volume] 0 := by
  rw [← hg.norm_euclideanL2, norm_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  have hp (p : WithLp 2 (Vel × Vel)) : Real.sqrt ((1 + ‖p‖ ^ 2) ^ a) ≠ 0 := by positivity
  let F : Lp ℂ 2 (volume : Measure (WithLp 2 (Vel × Vel))) := 𝓕 (physicalL2 hg.2.1)
  have hi : (⇑hg.euclideanL2 =ᵐ[volume] 0) ↔ F = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    constructor
    · intro he
      filter_upwards [hg.coe_euclideanL2, he] with p h1 h2
      exact (smul_eq_zero.mp (h1.symm.trans h2)).resolve_left (hp p)
    · intro he
      filter_upwards [hg.coe_euclideanL2, he] with p h1 h2
      change F p = 0 at h2
      change hg.euclideanL2 p = _ • F p at h1
      rw [h1, h2, smul_zero, Pi.zero_apply]
  have hnorm : ‖F‖ = ‖physicalL2 hg.2.1‖ := Lp.norm_fourier_eq _
  rw [hi, ← norm_eq_zero, hnorm, norm_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  have hphysical : ⇑(physicalL2 hg.2.1) =ᵐ[volume] euclideanProfile g :=
    (memLp_euclideanProfile hg.2.1).coeFn_toLp
  constructor
  · intro he
    have hm := WithLp.volume_preserving_toLp Vel Vel
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp (hphysical.symm.trans he)] with z hz
    exact Complex.ofReal_eq_zero.mp hz
  · intro he
    apply hphysical.trans
    have hm := WithLp.volume_preserving_ofLp Vel Vel
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp he] with z hz
    exact Complex.ofReal_eq_zero.mpr hz

end MemSobolev

/-- The canonical L² curve remains continuous under the Euclidean identification. -/
theorem ContinuousSobolev.continuous_euclideanL2 (hf : ContinuousSobolev a f) :
    Continuous (fun t : Icc (0 : ℝ) 2 => (hf.1 t t.property).euclideanL2) :=
  (Lp.isometry_compMeasurePreserving (WithLp.volume_preserving_ofLp Vel Vel)).continuous.comp
    hf.continuous_toL2

/-- A formulation of membership using only the L² Fourier isometry
on the six-dimensional Euclidean product, without a Fourier integral. -/
theorem memSobolev_iff_plancherel : MemSobolev a g ↔
    Integrable g ∧ ∃ h₂ : MemLp g 2,
      MemLp (weightedPlancherel a h₂) 2 := by
  constructor
  · intro hg
    exact ⟨hg.1, hg.2.1, (memLp_congr_ae hg.coe_euclideanL2).mp (Lp.memLp hg.euclideanL2)⟩
  · rintro ⟨hg, h₂, hF⟩
    exact memSobolev_iff.mpr ⟨hg, h₂,
      (memLp_congr_ae (weighted_of_euclidean hg h₂ (hF.toLp _) hF.coeFn_toLp)).mp (Lp.memLp _)⟩

/-- The vector F represents the weighted Euclidean Fourier transform of the
finite-mass L² density g in the sense of Plancherel. -/
def RepresentsSobolev (a : ℝ) (g : Vel × Vel → ℝ)
    (F : Lp ℂ 2 (volume : Measure (WithLp 2 (Vel × Vel)))) : Prop :=
  Integrable g ∧ ∃ h₂ : MemLp g 2,
    ⇑F =ᵐ[volume] weightedPlancherel a h₂

/-- Any vector representing a density by the Plancherel transform has
exactly the stated phase norm. -/
theorem RepresentsSobolev.norm_eq {F : Lp ℂ 2 (volume : Measure (WithLp 2 (Vel × Vel)))}
    (hF : RepresentsSobolev a g F) : ‖F‖ = phaseNorm a g := by
  obtain ⟨hg, h₂, hrep⟩ := hF
  have hm := memSobolev_iff_plancherel.mpr
    ⟨hg, h₂, (memLp_congr_ae hrep).mp (Lp.memLp F)⟩
  have he : F = hm.euclideanL2 := Lp.ext (hrep.trans hm.coe_euclideanL2.symm)
  rw [he, hm.norm_euclideanL2]

/-- Equivalence of the slab condition with norm continuity of the
weighted L² Fourier transforms on Euclidean phase space. -/
theorem continuousSobolev_iff_plancherel : ContinuousSobolev a f ↔
    ∃ F : ℝ → Lp ℂ 2 (volume : Measure (WithLp 2 (Vel × Vel))), ContinuousOn F (Icc 0 2) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, RepresentsSobolev a (fun z => f t z.1 z.2) (F t) := by
  constructor
  · intro hf
    obtain ⟨G, hc, hG⟩ := continuousSobolev_iff.mp hf
    have hm := WithLp.volume_preserving_ofLp Vel Vel
    let T := Lp.compMeasurePreserving (E := ℂ) (p := 2) _ hm
    refine ⟨fun t => T (G t), ?_, ?_⟩
    · exact (Lp.isometry_compMeasurePreserving hm).continuous.comp_continuousOn hc
    · intro t ht
      obtain ⟨hg, h₂, hrep⟩ := hG t ht
      exact ⟨hg, h₂, euclidean_of_weighted hg h₂ (G t) hrep⟩
  · rintro ⟨F, hc, hF⟩
    have hm := WithLp.volume_preserving_toLp Vel Vel
    let T := Lp.compMeasurePreserving (E := ℂ) (p := 2) _ hm
    refine continuousSobolev_iff.mpr ⟨fun t => T (F t), ?_, ?_⟩
    · exact (Lp.isometry_compMeasurePreserving hm).continuous.comp_continuousOn hc
    · intro t ht
      obtain ⟨hg, h₂, hrep⟩ := hF t ht
      exact ⟨hg, h₂, weighted_of_euclidean hg h₂ (F t) hrep⟩

end Boltzmann
