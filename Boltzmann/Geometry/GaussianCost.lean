module

public import Boltzmann.Geometry.GaussianPair
public import Boltzmann.Construction.Regular
public import Boltzmann.Angular.Regularisation

/-!
# Absolute cutoff estimate with a Gaussian component

In the cutoff case of Proposition 3 the two summands of a product bound
can be estimated with separate gain quotients. The same rate integrates
both, with a constant depending only on the radial order.

Section 4 (`sec:construction`). See `Geometry.Gaussian.regular_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open MeasureTheory Set
open scoped ENNReal

variable {p γ s t B D K : ℝ} {x : Vel} {g h : Vel → ℝ}

private def polyTerm (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) (ρ : ℝ) (ω : Vel) : ℝ≥0∞ :=
  if 0 * L x v < ‖z - v‖ * ρ then
    ENNReal.ofReal (‖z - v‖ ^ γ * W p t x z * (1 + ‖z - v‖ / bracket v) ^ l *
      (1 + W p t x (v + jump v z ρ ω) / W p t x v)) else 0

private theorem absolute_le (hb : ProductBound p t x B D g h)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D) (γ : ℝ) (l : ℕ)
    {v z : Vel} (hz : z ≠ v) {ρ : ℝ} (hρ : 0 < ρ) (ω : Vel) :
    ENNReal.ofReal (absolutePair K γ (fun z => |g z|) (fun w => ‖h w‖) v z ρ ω) ≤
      ENNReal.ofReal (2 * K * B * gaussianWeight p t x v) * gaussianTerm p γ l t x v z ρ ω +
      ENNReal.ofReal (2 * K * D * W p t x v) * polyTerm p γ l t x v z ρ ω := by
  have hz' : 0 * L x v < ‖z - v‖ * ρ := by
    rw [zero_mul]
    exact mul_pos (norm_sub_pos_iff.mpr hz) hρ
  have hG := gaussianWeight_pos p t x v
  have hW := W_pos p t x v
  rw [gaussianTerm, polyTerm, ite_eq_left hz',
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal (hb.absolute hK hB hD γ l v z ρ ω)).trans
    ENNReal.ofReal_add_le

/-- Bound the absolute cost by the two collision integrals before converting
them back to real values. -/
theorem ProductBound.cost {a : ℝ → ℝ} {μ : Measure ℝ}
    (hb : ProductBound p t x B D g h) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : RadialControl a γ K) (A : AngularLaw s false) (hμ : μ ≤ A.μ)
    (hh : Continuous h) (l : ℕ) (v : Vel) :
    carlemanCost a μ (fun z => |g z|) h v ≤
      ENNReal.ofReal (2 * K * B * gaussianWeight p t x v) *
        jumpIntegral A.μ v (gaussianTerm p γ l t x v) +
      ENNReal.ofReal (2 * K * D * W p t x v) * large A.μ 0 p γ l t x v := by
  let F := fun z ρ ω => ENNReal.ofReal (2 * K * B * gaussianWeight p t x v) *
    gaussianTerm p γ l t x v z ρ ω
  let G := fun z ρ ω => ENNReal.ofReal (2 * K * D * W p t x v) * polyTerm p γ l t x v z ρ ω
  have hm : Measurable (fun a : Vel × ℝ × Vel => F a.1 a.2.1 a.2.2) := by
    unfold F gaussianTerm gaussianWeight Y bracket jump
    fun_prop
  rw [← jumpIntegral_const_mul, show large A.μ 0 p γ l t x v =
    jumpIntegral A.μ v (polyTerm p γ l t x v) from rfl, ← jumpIntegral_const_mul,
    ← jumpIntegral_add _ _ (F := F) hm G]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ne volume v] with z hz
  refine (lintegral_mono' hμ (fun _ => le_rfl)).trans (lintegral_mono_ae ?_)
  filter_upwards [A.ae_mem] with ρ hρ
  exact (angularDifference_cost (G := fun z => |g z|) ha hρ hh (abs_nonneg (g z)) v).trans
    (lintegral_mono (absolute_le hb ha.nonneg hB hD γ l hz hρ.1))

/-- The common rate controls a Gaussian product together with its
polynomial error. -/
theorem ProductBound.collision {a : ℝ → ℝ} {μ : Measure ℝ}
    (hb : ProductBound p t x B D g h) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : RadialControl a γ K) (hp : Parameters p γ s false) (A : AngularLaw s false)
    (hμ : μ ≤ A.μ) (hh : Continuous h) (v : Vel) :
    |carleman a μ g h v| ≤ rate p γ A t x v *
      (2 * K * B * gaussianWeight p t x v + 2 * K * D * W p t x v) := by
  have hk := ha.nonneg
  have hg := gaussianWeight_pos p t x v
  have hw := W_pos p t x v
  have he := rate_nonneg p γ A t x v
  have hr := rate_bounds hp A t x v
  apply abs_carleman_le (by positivity)
  refine (hb.cost hB hD ha A hμ hh (ell p γ s) v).trans ?_
  conv_rhs => rw [mul_comm (rate _ _ _ _ _ _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  exact add_le_add (mul_le_mul_right hr.1 _) (mul_le_mul_right hr.2 _)

/-- Every radial order admits a common coefficient independent of the
velocity, point of evaluation, time, and regularisation index. -/
theorem regular_bound (hp : Parameters p γ s false) (A : AngularLaw s false) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {f g : Gas} {t B D : ℝ} {x : Vel},
      0 ≤ B → 0 ≤ D → ProductBound p t x B D (f t x) (g t x) → Continuous (g t x) →
      ∀ v, |regularQ γ (A.μn n) n j f g t x v| ≤
        rate p γ A t x v * (C * B * gaussianWeight p t x v + C * D * W p t x v) := by
  obtain ⟨K,hK,hk⟩ := radialWord_control hp.γ_gt hp.γ_le j
  refine ⟨2 * K, by positivity, ?_⟩
  intro n hn f g t B D x hB hD hb hc v
  exact hb.collision hB hD (hk n (Nat.cast_pos.mpr hn)) hp A (A.μn_le n) hc v

end Boltzmann.Geometry.Gaussian
