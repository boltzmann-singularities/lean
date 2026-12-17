module

public import Boltzmann.Construction.Compensated

/-!
# Convergence and bounds for the bilinear collision integral

Equation (4.4) `eq:bilin` for arbitrary nonnegative real velocity powers.
The estimate applies to all angular submeasures and to both the regularised
and limiting radial coefficients. The second profile may be Borel in the
cutoff case. In the noncutoff case its velocity Hessian is controlled on
the small ball, as in the Taylor step of the paper. Absolute convergence
is asserted after the azimuthal averaging in (2.1) `eq:change`.

Main declarations
* `bilinear_integrable`
* `bilinear_integrable_vector`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory Geometry
open scoped ENNReal

variable {p γ s j K Ch t : ℝ} {N : Bool} {x v : Vel}
variable {a : ℝ → ℝ} {μ : Measure ℝ} {g h : Vel → ℝ}

private theorem PowerBound.bounded (hp : Parameters p γ s N)
    (hh : PowerBound p j t x Ch (fun w => ‖h w‖)) (hj : j ≤ (ell p γ s : ℝ))
    (w : Vel) : ‖h w‖ ≤ Ch := by
  have hc := hh.nonneg
  have hv := bracket_pos w
  have hle : j ≤ p := by linarith [hp.far_degree_neg, hp.γ_gt]
  refine (hh.le w).trans ((mul_le_mul_of_nonneg_left
    (W_le_tail (by linarith [hp.p_gt] : 0 ≤ p) t x w) (by positivity)).trans ?_)
  rw [mul_assoc, ← Real.rpow_add hv]
  exact mul_le_of_le_one_right hc
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith))

private theorem cost_circle {z : Vel} {ρ : ℝ} (ha : RadialControl a γ K)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hh : Measurable h) (hb : ∀ w, ‖h w‖ ≤ Ch) (v : Vel) :
    ENNReal.ofReal (|g z| * ‖angularDifference a h v z ρ‖) ≤
      ∫⁻ ω, ENNReal.ofReal (absolutePair K γ (fun w => |g w|) (fun w => ‖h w‖) v z ρ ω)
        ∂azimuth (z-v) := by
  have hK := ha.nonneg
  have hf := (CompensatedIntegral.circle hh hb v z ρ).norm
  have hI : Integrable (absolutePair K γ (fun w => |g w|) (fun w => ‖h w‖) v z ρ)
      (azimuth (z-v)) := (((integrable_const (‖h v‖)).add hf).const_mul
    (2 * K * ‖z-v‖ ^ γ)).const_mul |g z|
  have hp : 0 ≤ᵐ[azimuth (z-v)] absolutePair K γ (fun w => |g w|) (fun w => ‖h w‖)
      v z ρ := Eventually.of_forall fun ω => by
    change 0 ≤ |g z| * (2 * K * ‖z-v‖ ^ γ * (‖h v‖ + ‖h (v + jump v z ρ ω)‖))
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hI hp]
  unfold absolutePair
  rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) hf, integral_const]
  simp only [probReal_univ, one_smul]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs (a ‖z-v‖), mul_add, add_comm]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (ha.loss (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (by linarith : K ≤ 2 * K) (by positivity))
  · exact mul_le_mul (ha.gain (norm_nonneg _) hρ) (norm_integral_le_integral_norm _)
      (norm_nonneg _) (by positivity)

private theorem cost_measurable (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
    ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {x v : Vel} {i j Cg Ch : ℝ} {g h : Vel → ℝ},
    PowerBound p i t x Cg (fun z => |g z|) → PowerBound p j t x Ch (fun w => ‖h w‖) →
    Measurable h → (N = true → ContDiff ℝ 2 h ∧ ∀ w : Vel, ‖w-v‖ ≤ L x v / 16 →
      ‖iteratedFDeriv ℝ 2 h w‖ ≤ Ch * bracket v ^ j * W p t x v / L x v ^ 2) →
    i + j ≤ (ell p γ s : ℝ) →
    carlemanCost a μ (fun z => |g z|) h v ≤ ENNReal.ofReal
      (C * K * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v) := by
  cases N with
  | true =>
    obtain ⟨C,hC,hc⟩ := PowerBound.cost hp A
    refine ⟨C,hC,?_⟩
    intro μ hμ a K ha t ht ht' x v i j Cg Ch g h hg hh _ hT hij
    exact hc hμ ha ht ht' hg hh (hT rfl).1.continuous hT hij
  | false =>
    refine ⟨2, by norm_num, ?_⟩
    intro μ hμ a K ha t ht ht' x v i j Cg Ch g h hg hh hf _ hij
    have hρ := A.ae_mem.filter_mono (ae_mono hμ)
    have hb := hh.bounded hp (by linarith [hg.exponent])
    have hm : carlemanCost a μ (fun z => |g z|) h v ≤
        absoluteLarge μ 0 K γ (fun z => |g z|) (fun w => ‖h w‖) x v := by
      rw [absoluteLarge_zero hρ]
      apply lintegral_mono
      intro z
      apply lintegral_mono_ae
      filter_upwards [hρ] with ρ hρ
      exact cost_circle ha hρ hf hb v
    have hK := ha.nonneg
    have hCg := hg.nonneg
    have hCh := hh.nonneg
    have hV := bracket_pos v
    have hW := W_pos p t x v
    have he := (large_mono hμ 0 p γ (ell p γ s) t x v).trans
      (large_le_collisionWeight hp A ht ht' x v)
    refine (hm.trans (hg.large hρ hh hij hK 0 γ v)).trans ((mul_le_mul_right he _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)

/-- Scalar (4.4) with absolute convergence after azimuthal averaging.
In (C) both slots may be measurable, with no derivative estimates.
In (N) the velocity Hessian is controlled only near the evaluation
point. The constant works for every allowed real pair of powers. -/
theorem bilinear_integrable (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
    ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {x v : Vel} {i j Cg Ch : ℝ} {g h : Vel → ℝ},
    0 ≤ Cg → 0 ≤ Ch → 0 ≤ i → 0 ≤ j → i + j ≤ (ell p γ s : ℝ) →
    AEMeasurable g volume → Measurable h →
    (∀ z, |g z| ≤ Cg * bracket z ^ i * W p t x z) →
    (∀ w, |h w| ≤ Ch * bracket w ^ j * W p t x w) →
    (N = true → ContDiff ℝ 2 h ∧ ∀ w : Vel, ‖w-v‖ ≤ L x v / 16 →
      ‖iteratedFDeriv ℝ 2 h w‖ ≤ Ch * bracket v ^ j * W p t x v / L x v ^ 2) →
    CompensatedIntegral a μ g h v
      (C * K * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v) := by
  obtain ⟨C,hC,hc⟩ := cost_measurable hp A
  refine ⟨C,hC,?_⟩
  intro μ hμ a K ha t ht ht' x v i j Cg Ch g h hCg hCh hi hj hij hmg hmh hg hh hT
  have hG : PowerBound p i t x Cg (fun z => |g z|) := ⟨hi,hCg,fun _ => abs_nonneg _,hg⟩
  have hH : PowerBound p j t x Ch (fun w => ‖h w‖) := ⟨hj,hCh,fun _ => norm_nonneg _,hh⟩
  have hK := ha.nonneg
  have hV := bracket_pos v
  have hW := W_pos p t x v
  have hE := zero_lt_one.trans_le (one_le_collisionWeight p γ s A t x v)
  exact CompensatedIntegral.of_cost A hμ ha hmg hmh (hH.bounded hp (by linarith))
    (fun hN => (hT hN).1) (by positivity) (hc hμ ha ht ht' hG hH hmh hT hij)

/-- The absolute integral and operator norm estimates for a vector in the
first slot. The single constant B is independent of the dimension. -/
structure CompensatedVector {ι : Type*} [Fintype ι] (a : ℝ → ℝ) (μ : Measure ℝ)
    (G : ι → Vel → ℝ) (h : Vel → ℝ) (v : Vel) (B : ℝ) : Prop where
  /-- All three successive integrals converge for each coordinate. -/
  component : ∀ l, CompensatedIntegral a μ (G l) h v B
  /-- Convergence of the full vector after averaging in azimuth. -/
  joint : Integrable (fun u : Vel × ℝ =>
    angularDifference a h v u.1 u.2 • pack G u.1) (volume.prod μ)
  /-- The integral of the Euclidean norm also satisfies (4.4). -/
  absolute : (∫ u : Vel × ℝ, ‖angularDifference a h v u.1 u.2 • pack G u.1‖ ∂volume.prod μ) ≤ B
  /-- The vector form of (4.4). -/
  bound : ‖pack (fun l => carleman a μ (G l) h) v‖ ≤ B

private theorem CompensatedVector.of_components [SFinite μ] {ι : Type*} [Fintype ι]
    {G : ι → Vel → ℝ} {B : ℝ} (ha : Measurable a) (hg : AEMeasurable (pack G) volume)
    (hh : Measurable h) (hc : ∀ l, CompensatedIntegral a μ (G l) h v B)
    (hn : CompensatedIntegral a μ (fun w => ‖pack G w‖) h v B) :
    CompensatedVector a μ G h v B := by
  let F := fun u : Vel × ℝ => angularDifference a h v u.1 u.2 • pack G u.1
  have he (u : Vel × ℝ) :
      ‖F u‖ = |carlemanSlice a (fun w => ‖pack G w‖) h v u| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    simp only [carlemanSlice, abs_mul, abs_of_nonneg (norm_nonneg _), angularDifference,
      smul_eq_mul, gainFactor, stretch, velocityAverage, jump]
  have hm : AEStronglyMeasurable F (volume.prod μ) :=
    (CompensatedIntegral.measurable_difference ha hh v).aestronglyMeasurable.smul
      hg.aestronglyMeasurable.comp_fst
  have hi : Integrable F (volume.prod μ) := hn.joint.mono hm
    (Eventually.of_forall fun u => (he u).le)
  have habs : (∫ u, ‖F u‖ ∂volume.prod μ) ≤ B :=
    (integral_congr_ae (Eventually.of_forall he)).trans_le hn.absolute
  refine ⟨hc,hi,habs,?_⟩
  have heq : pack (fun l => carleman a μ (G l) h) v = ∫ u, F u ∂volume.prod μ := by
    apply PiLp.ext
    intro l
    let πl := EuclideanSpace.proj (𝕜 := ℝ) l
    change carleman a μ (G l) h v = πl (∫ u, F u ∂volume.prod μ)
    rw [← πl.integral_comp_comm hi, carleman_eq_slice, ← integral_prod _ (hc l).joint]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => mul_comm (G l u.1) (angularDifference a h v u.1 u.2)
  rw [heq]
  exact (norm_integral_le_integral_norm _).trans habs

/-- The same estimates and absolute convergence in arbitrary finite
Euclidean dimension. The constant is chosen before the index type and
both real exponents. -/
theorem bilinear_integrable_vector (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
    ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {ι : Type*} [Fintype ι] {x v : Vel} {i j Cg Ch : ℝ} {G : ι → Vel → ℝ} {h : Vel → ℝ},
    0 ≤ Cg → 0 ≤ Ch → 0 ≤ i → 0 ≤ j → i + j ≤ (ell p γ s : ℝ) →
    (∀ l, AEMeasurable (G l) volume) → Measurable h →
    (∀ z, ‖pack G z‖ ≤ Cg * bracket z ^ i * W p t x z) →
    (∀ w, |h w| ≤ Ch * bracket w ^ j * W p t x w) →
    (N = true → ContDiff ℝ 2 h ∧ ∀ w : Vel, ‖w-v‖ ≤ L x v / 16 →
      ‖iteratedFDeriv ℝ 2 h w‖ ≤ Ch * bracket v ^ j * W p t x v / L x v ^ 2) →
    CompensatedVector a μ G h v
      (C * K * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v) := by
  obtain ⟨C,hC,hc⟩ := bilinear_integrable hp A
  refine ⟨C,hC,?_⟩
  intro μ hμ a K ha t ht ht' ι _ x v i j Cg Ch G h hCg hCh hi hj hij hmg hmh hg hh hT
  have : SigmaFinite A.μ := by rw [A.μ_eq]; infer_instance
  have : SigmaFinite μ := Measure.sigmaFinite_of_le _ hμ
  have hm : AEMeasurable (pack G) volume :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr hmg)
  refine CompensatedVector.of_components ha.measurable hm hmh ?_ ?_
  · exact fun l => hc hμ ha ht ht' hCg hCh hi hj hij (hmg l) hmh
      (fun z => (abs_le_pack G z l).trans (hg z)) hh hT
  · exact hc hμ ha ht ht' hCg hCh hi hj hij hm.norm hmh
      (fun z => (abs_of_nonneg (norm_nonneg _)).trans_le (hg z)) hh hT

end Boltzmann
