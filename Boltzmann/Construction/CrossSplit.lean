module

public import Boltzmann.Construction.CrossTail
public import Boltzmann.Construction.Continuity
public import Boltzmann.Construction.Regular
public import Boltzmann.Geometry.CrossTerms

/-!
# Subtracting the linear variation in the cross terms

In Section 4, (4.8) `eq:cross`, the cross jumps in the small ball are compensated
by azimuthal reflection. We isolate the Taylor remainder and charge all other
terms to a quadratic expression in lower orders.

Main declarations
* `crossProduct`
* `cross_split`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Geometry Fixed Filter

/-- The scalar Taylor remainder at the sampled velocity. -/
def jumpRemainder (h : Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  h (v + offset u) - h v - fderiv ℝ h v (offset u)

/-- Measurability of the Taylor term on the product space. -/
theorem measurable_jumpRemainder {h : Vel → ℝ} (hh : Measurable h) (v : Vel) :
    Measurable (jumpRemainder h v) := by
  have ho := measurable_offset
  have hd := (fderiv ℝ h v).continuous.measurable
  unfold jumpRemainder
  fun_prop

/-- Product left in the cross term after removing the linear
variation and estimating the regularised radial coefficients. -/
def crossProduct (γ : ℝ) (n : ℕ) (B : ℝ) (g h : Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  B * |radialApprox γ n ‖u.1‖ * g (v+u.1)| * |jumpRemainder h v u|

private theorem integral_split_linear {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {B C D : ℝ} {F H G J : X → ℝ}
    (hS : MeasurableSet S) (hB : 0 ≤ B) (hF : Integrable F μ) (hH : Measurable H)
    (h0 : (∫ x in S, H x ∂μ) = 0)
    (hG : IntegralBound G C (μ.restrict S)) (hJ : IntegralBound J D (μ.restrict Sᶜ))
    (hs : ∀ᵐ x ∂μ.restrict S, |B * F x - H x| ≤ G x)
    (hl : ∀ᵐ x ∂μ.restrict Sᶜ, |B * F x| ≤ J x) :
    B * |∫ x, F x ∂μ| ≤ C + D := by
  have hi := hF.const_mul B
  have hi' : Integrable (fun x => B * F x) (μ.restrict S) := hi.restrict
  have hu : Integrable (fun x => B * F x - H x) (μ.restrict S) :=
    hG.integrable.mono' (hi'.aestronglyMeasurable.sub hH.aestronglyMeasurable)
      (hs.mono fun x hx => by rwa [Real.norm_eq_abs])
  have hh : Integrable H (μ.restrict S) := by
    simpa only [sub_sub_cancel] using hi'.sub' hu
  have hsub : |∫ x in S, B * F x ∂μ| ≤ C := by
    have hle := (abs_integral_le_integral_abs.trans
      (integral_mono_ae hu.abs hG.integrable hs)).trans hG.le
    rwa [integral_sub hi' hh, h0, sub_zero] at hle
  rw [← abs_of_nonneg hB, ← abs_mul, ← integral_const_mul, ← integral_add_compl hS hi]
  exact (abs_add_le _ _).trans (add_le_add hsub (abs_integral_le_integral_abs.trans
    ((integral_mono_ae hi.restrict.abs hJ.integrable hl).trans hJ.le)))

variable {p γ s C B R t : ℝ} {n : ℕ} {a : ℝ → ℝ} {g h : Gas} {x v : Vel} {u : Sample}

private theorem gain_radial (hp : Parameters p γ s true) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r ρ : ℝ}, 0 < n → 0 ≤ r → ρ ∈ Ioc (0 : ℝ) 1 →
      |gainFactor (radialWord γ n j) r ρ| ≤ C * radialApprox γ n r := by
  obtain ⟨K,hK,h⟩ := radial_coefficients hp.γ_gt hp.γ_le j
  refine ⟨K,hK,fun {n r ρ} hn hr hρ => ?_⟩
  have ha := (h n r ρ hn hr hρ).2
  rw [gainFactor, mul_comm r]
  have hρ' := hρ.1
  have hρ₂ : ρ ^ 2 ≤ 1 := by nlinarith [hρ.2]
  let b := radialWord γ n j r
  let c := Real.sqrt (1 + ρ ^ 2) ^ 3 * radialWord γ n j (Real.sqrt (1 + ρ ^ 2) * r)
  have hb : |c-b| ≤ |c-b| / ρ ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right (abs_nonneg _) hρ₂)
  have ht := abs_add_le b (c-b)
  rw [add_sub_cancel] at ht
  exact ht.trans ((add_le_add le_rfl hb).trans ha)

private theorem cross_small_le (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hg : SliceBound p t R g) (hh : SliceBound p t R h)
    (ha : RadialControl a γ C) (hρ : u.2.1 ∈ Ioc (0 : ℝ) 1)
    {K : ℝ} (hn : 0 < n)
    (hk : |gainFactor a ‖u.1‖ u.2.1| ≤ K * radialApprox γ n ‖u.1‖) :
    |B * term a (g t x) (h t x) v u -
      B * Cross.linear a (g t x) (h t x) v u| ≤
    K * crossProduct γ n B (g t x) (h t x) v u +
      (B * C * R^2 * W p t x v) * (‖u.1‖ ^ γ * W p t x (v+u.1) * u.2.1 ^ 2) := by
  have hn' := radialApprox_nonneg γ (Nat.cast_pos.mpr hn) (norm_nonneg u.1)
  have h₁ : |B * Cross.remainder a (g t x) (h t x) v u| ≤
      K * crossProduct γ n B (g t x) (h t x) v u := by
    rw [Cross.remainder, Principal.gainRate, abs_mul, abs_mul, abs_mul, abs_of_nonneg hB]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (abs_nonneg _)) hB) ?_
    simp only [crossProduct, abs_mul, abs_of_nonneg hn', jumpRemainder]
    exact le_of_eq (by ring)
  have h₂ : |B * Cross.variation a (g t x) (h t x) v u| ≤
      (B * C * R^2 * W p t x v) * (‖u.1‖ ^ γ * W p t x (v+u.1) * u.2.1 ^ 2) := by
    rw [abs_mul, abs_of_nonneg hB]
    exact (mul_le_mul_of_nonneg_left (Cross.variation_le ha hR (hg x) (hh x) hρ) hB).trans_eq
      (by ring)
  rw [Cross.term_eq]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h₁ h₂))
  ring_nf

/-- Estimate the collision term from a bound on the compensated product.
Only the term quadratic in lower orders has a δ-dependent constant. -/
theorem cross_split (hp : Parameters p γ s true) (A : AngularLaw s true)
    (j : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/16 → ∃ D : ℝ, 0 < D ∧
    ∀ {B R Y t : ℝ} {n : ℕ} {g h : Gas} {x v : Vel},
    0 ≤ B → 0 ≤ R → 0 < n → t ∈ Icc (0 : ℝ) 2 → t ≠ 1 →
    KernelSlice p t g → KernelSlice p t h → SliceBound p t R g → SliceBound p t R h →
    IntegralBound (crossProduct γ n B (g t x) (h t x) v) Y
      ((sampleLaw (A.μn n)).restrict (crossSamples δ d x v)) →
    B * |regularQ γ (A.μn n) n j g h t x v| ≤
      K * Y + D * B * R^2 * E (eta p γ s) t x v * W p t x v := by
  obtain ⟨K,hK,hgain⟩ := gain_radial hp j
  obtain ⟨C,hC,hcoeff⟩ := radialWord_control hp.γ_gt hp.γ_le j
  obtain ⟨J,hJ,hangle⟩ := angular_moment hp A
  refine ⟨K,hK,fun {δ} hδ hδ' => ?_⟩
  obtain ⟨D,hD,htail⟩ := cross_tail hp A hd hδ hδ'
  refine ⟨C*J + 2*C*D, by positivity, ?_⟩
  intro B R Y t n g h x v hB hR hn ht ht' cg ch hg hh hY
  let a := radialWord γ n j
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : RadialControl a γ C := hcoeff n hn'
  obtain ⟨_,_,ha'⟩ := radialWord_control_fixed hp.γ_gt hp.γ_le j hn'
  have hi := integrable_slice (by linarith [hp.p_gt] : 3 < p)
    (lt_min hp.γ_gt (by norm_num)) (min_le_right _ _) (A.ae_mem_n n) ha' cg ch x v
  let L₀ := fun u => B * Cross.linear a (g t x) (h t x) v u
  have hm : Measurable L₀ := by
    have mg := (cg.velocity x).measurable
    have mb := (fderiv ℝ (h t x) v).continuous.measurable
    have mo := measurable_offset
    have ma := ha.measurable
    unfold L₀ Cross.linear Principal.gainRate gainFactor
    fun_prop
  have h₀ : (∫ u in crossSamples δ d x v, L₀ u ∂sampleLaw (A.μn n)) = 0 := by
    unfold L₀
    rw [integral_const_mul, Cross.linear_integral, mul_zero]
  have hW := W_pos p t x v
  have hs : crossSamples δ d x v ⊆ smallSamples (1/16) x v :=
    inter_subset_left.trans (smallSamples_subset hδ' x v)
  have hj := (hangle n t ht ht' x v).mono_measure
    (fun u => mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (W_pos _ _ _ _).le) (sq_nonneg _)) (Measure.restrict_mono hs le_rfl)
  have hsmall := (hY.const_mul hK.le).add (hj.const_mul
    (show 0 ≤ B * C * R^2 * W p t x v by positivity))
  have hlarge := (htail n t ht ht' x v).const_mul (show 0 ≤ B * (2*C) * R^2 by positivity)
  have hρ := Fixed.ae_angle (A.ae_mem_n n)
  unfold regularQ
  rw [← integral_term (ch.velocity x) hi]
  refine (integral_split_linear (measurableSet_crossSamples _ _ _ _) hB hi hm h₀
    hsmall hlarge ?_ ?_).trans_eq (by ring)
  · filter_upwards [ae_restrict_of_ae hρ] with u hu
    exact cross_small_le hB hR hg hh ha hu hn (hgain hn' (norm_nonneg _) hu)
  · filter_upwards [ae_restrict_of_ae hρ] with u hu
    rw [abs_mul, abs_of_nonneg hB]
    exact (mul_le_mul_of_nonneg_left (Cross.term_le_envelope ha hR (hg x) (hh x) hu)
      hB).trans_eq (by ring)

end Boltzmann
