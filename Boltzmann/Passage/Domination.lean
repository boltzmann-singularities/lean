module

public import Boltzmann.Passage.Radial
public import Boltzmann.Passage.Outside

/-!
# Joint domination in partner and angular variables

The azimuthal average in §5 must precede domination, since at small
angles the first-order term is generally not absolutely integrable.
After cancellation the common majorant is a product of an integrable
velocity tail with ρ². This also gives the integrability needed in
`hasCollision_of_integrable` for the original scattering limit.

Section 5 (`sec:limit`). See `Passage.Outside.hasCollision` and `Passage.carleman_eq_prod`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Passage
open MeasureTheory Set Filter

/-- The common angular and velocity majorant on a free line off the focus. -/
def majorant (p γ K A M : ℝ) (v : Vel) (z : Vel × ℝ) : ℝ :=
  (K + 1) * A * M * (‖v - z.1‖ ^ γ * bracket z.1 ^ (-p)) * z.2 ^ 2

variable {p γ s K A M : ℝ} {N : Bool} {a : ℝ → ℝ} {v : Vel} {g : Vel → ℝ}

/-- Local integrability at the diagonal uses γ > −3 and at infinity we
need only p > 4, since the factor r² was already handled in the tail. -/
theorem integrable_majorant (hp : Parameters p γ s N) (L : AngularLaw s N)
    (K A M : ℝ) (v : Vel) :
    Integrable (majorant p γ K A M v) (volume.prod L.μ) := by
  let : SFinite L.μ := Fast.angular_sFinite L
  exact ((integrable_radial_tail (show 4 < p by linarith [hp.p_gt]) hp.γ_gt hp.γ_le v
    ).const_mul ((K + 1) * A * M)).mul_prod L.integrable_sq

private theorem radial_average {r ρ a b u w : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : |a| ≤ r ^ γ) (hb : |b - a| ≤ K * r ^ γ * ρ ^ 2)
    (hu : |u| ≤ M) (hd : |u - w| ≤ M * (r * ρ) ^ 2) :
    |b * u - a * w| ≤ (1 + r ^ 2) * ((K + 1) * M * r ^ γ * ρ ^ 2) := by
  rw [show b * u - a * w = (b - a) * u + a * (u - w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hb hu (abs_nonneg _) (by positivity))
    (mul_le_mul ha hd (abs_nonneg _) (by positivity))).trans ?_
  calc
    _ = (K + r ^ 2) * (M * r ^ γ * ρ ^ 2) := by ring
    _ ≤ (1 + r ^ 2) * (K + 1) * (M * r ^ γ * ρ ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hK (sq_nonneg r)]) (by positivity)
    _ = _ := by ring

/-- Domination of the actual Carleman integrand. -/
theorem Outside.le_majorant (hg : Outside p A M v g) (ha : Radial γ K a) (hK : 0 ≤ K)
    (z : Vel) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    ‖carlemanSlice a g g v (z, ρ)‖ ≤ majorant p γ K A M v (z, ρ) := by
  let r := ‖z - v‖
  have hr : 0 ≤ r := norm_nonneg _
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg.bound v)
  have hm : |∫ ω, g (v + (r * ρ) • ω) ∂azimuth (z - v)| ≤ M := by
    have h : ∀ᵐ ω ∂azimuth (z - v), ‖g (v + (r * ρ) • ω)‖ ≤ M :=
      ae_of_all _ fun _ => hg.bound _
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h
  have h := radial_average hr hM hK (ha.upper _ hr) (ha.difference _ hr _ hρ) hm
    (hg.average (z-v) (r*ρ))
  simp only [Real.norm_eq_abs, carlemanSlice, abs_mul (g z)]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hg.tail z) (by positivity)).trans_eq ?_
  simp only [majorant, norm_sub_rev v z, r]
  ring

/-- Joint integrability, including under infinite angular mass. -/
theorem Outside.integrable (hg : Outside p A M v g) (hp : Parameters p γ s N)
    (L : AngularLaw s N) (ha : Radial γ K a) (hK : 0 ≤ K) :
    Integrable (carlemanSlice a g g v) (volume.prod L.μ) := by
  let : SFinite L.μ := Fast.angular_sFinite L
  apply (integrable_majorant hp L K A M v).mono'
    (measurable_slice ha.measurable hg.measurable hg.measurable v).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae L.ae_mem] with z hz
  exact hg.le_majorant ha hK z.1 hz

/-- At every ordinary point, the value used in the differential equation
agrees with the limit of the physical angular truncations. -/
theorem Outside.hasCollision (hg : Outside p A M v g) (hp : Parameters p γ s N)
    (L : AngularLaw s N) (hA : 0 ≤ A) :
    HasCollision γ L.μ g v (collision γ L.μ g g v) := by
  obtain ⟨K,hK,ha,_⟩ := common_radial hp.γ_le
  exact hasCollision_of_integrable hp L hg.measurable hA
    (fun w => (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right
      (sq_nonneg _))).trans (hg.tail w)) (hg.integrable hp L ha hK.le)

/-- A coefficient-independent formula for the averaged collision integral. -/
theorem carleman_eq_prod {μ : Measure ℝ} [SFinite μ]
    (hi : Integrable (carlemanSlice a g g v) (volume.prod μ)) :
    carleman a μ g g v = ∫ z, carlemanSlice a g g v z ∂volume.prod μ := by
  rw [carleman_eq_slice, integral_prod _ hi]

end Boltzmann.Passage
