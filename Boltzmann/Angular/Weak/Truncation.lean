module

public import Boltzmann.Angular.Weak.Angle
public import Boltzmann.Uniqueness.Power
public import Boltzmann.Geometry.LargeCutoff
public import Boltzmann.Construction.Compactness
public import Boltzmann.Data.Moments

/-!
# Testing the scattering limit at ordinary times

Section 5. The Carleman estimate for a hard angular truncation controls
the collision operator by a constant times V W on each fixed time slice
away from t = 1. This gives dominated convergence against the velocity
observable before using the exchange of the two pairs.

Section 5 (`sec:limit`). See `Symmetric.scattering_bound` and
`Symmetric.Bounds.tendsto_scattering`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Geometry Filter Topology Uniqueness

/-- Measurability in the incoming velocity, including the dependence
of the azimuthal probability measure on the pair. -/
theorem measurable_scatteringIntegral {a : ℝ → ℝ} (ha : Measurable a)
    (μ : Measure ℝ) [SFinite μ] {g h : Vel → ℝ} (hg : Measurable g) (hh : Measurable h) :
    Measurable (scatteringIntegral a μ g h) := by
  let F := fun z : (Vel × Vel) × ℝ => fun ω =>
    let v := z.1.1
    let w := z.1.2
    let σ := scatter (NormedSpace.normalize (v - w)) z.2 ω
    g (postW v w σ) * h (postV v w σ) - g w * h v
  have hm : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry postW postV scatter NormedSpace.normalize
    fun_prop
  have hω := stronglyMeasurable_integral_azimuth
    (e := fun z : (Vel × Vel) × ℝ => z.1.1 - z.1.2)
    (measurable_fst.fst.sub measurable_fst.snd) hm.stronglyMeasurable
  have hw := (ha.comp (measurable_fst.sub measurable_snd).norm).mul
    (hω.integral_prod_right' (ν := μ)).measurable
  exact (hw.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

namespace Symmetric
variable {p γ s K t M : ℝ} {N : Bool} {A : AngularLaw s N}
  {g : Vel → ℝ} {x : Vel} {φ : Test}

/-- At a fixed time the weight is bounded by a multiple of V. -/
theorem weight_bound (hp : Parameters p γ s N) (A : AngularLaw s N)
    (ht : t ∈ Icc (0 : ℝ) 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ x v, collisionWeight p γ s A t x v ≤ B * bracket v := by
  have hE := E_origin_bound hp.eta_nonneg hp.eta_lt_one t
  have hpos := zero_lt_one.trans_le (one_le_E (eta p γ s) t 0 0)
  cases N
  · obtain ⟨C, hC, hc⟩ := large_cutoff hp A
    refine ⟨_, add_pos hpos hC, fun x v => ?_⟩
    have hv := bracket_pos v
    have hl := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc t ht x v)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    simp only [collisionWeight, Bool.false_eq_true, ite_false, add_mul]
    exact add_le_add ((hE x v).trans_eq (mul_comm _ _)) hl
  · exact ⟨_, hpos, fun x v => by rw [collisionWeight_noncutoff, mul_comm]; exact hE x v⟩

/-- The factor V in the weight loses one velocity power. -/
theorem bracket_mul_W_le (hp : 0 ≤ p) (t : ℝ) (x v : Vel) :
    bracket v * W p t x v ≤ bracket v ^ (-(p - 1)) := by
  have hv := bracket_pos v
  apply (mul_le_mul_of_nonneg_left (W_le_tail hp t x v) hv.le).trans_eq
  rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add hv, Real.rpow_one]

/-- A velocity-integrable bound independent of the angular threshold. -/
theorem scattering_bound (hp : Parameters p γ s N) (A : AngularLaw s N)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1)
    (hg : ∀ v, RegularProfile N p t x v K g) :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b → ∀ v,
      |scatteringIntegral (fun r => r ^ γ) (A.μ.restrict (Icc b 1)) g g v| ≤
        C * bracket v ^ (-(p - 1)) := by
  obtain ⟨B, hB, hb⟩ := weight_bound hp A ht
  obtain ⟨C, hC, hc⟩ := power_bilinear hp A
  refine ⟨C * K * K * B, fun b h v => ?_⟩
  have : IsFiniteMeasure (A.μ.restrict (Icc b 1)) :=
    isFiniteMeasure_restrict.mpr (A.finite_outer_closed h).ne
  have hm := (hg v).continuous.measurable
  have hg' := (hg v).toProfile
  rw [scatteringIntegral_eq_carleman (by fun_prop) hm hm (hg'.finite hg' hp v)]
  apply (hc t ht ht' x v hg' (hg v) b h).trans
  have hK := hg'.nonneg
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb x v) (by positivity)) (W_pos p t x v).le).trans
  rw [← mul_assoc (C * K * K) B, mul_assoc (C * K * K * B)]
  exact mul_le_mul_of_nonneg_left (bracket_mul_W_le (by linarith [hp.p_gt]) t x v)
    (by positivity)

/-- Passing to the angular limit against a velocity test at an ordinary time. -/
theorem Bounds.tendsto_scattering (h : Bounds φ M) (hp : Parameters p γ s N)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1) (hg : ∀ v, RegularProfile N p t x v K g)
    (hq : ∀ v, HasCollision γ A.μ g v (collision γ A.μ g g v)) :
    Tendsto (fun b => ∫ v, slice φ t x v * scatteringIntegral (fun r => r ^ γ)
      (A.μ.restrict (Icc b 1)) g g v) (𝓝[>] 0)
      (𝓝 (∫ v, slice φ t x v * collision γ A.μ g g v)) := by
  obtain ⟨C, hc⟩ := scattering_bound hp A ht ht' hg
  have hm := (hg 0).continuous.measurable
  have hi := integrable_bracket_rpow_neg (show 3 < p - 1 by linarith [hp.p_gt])
  have : SFinite A.μ := by unfold AngularLaw.μ AngularLaw.thetaMeasure; infer_instance
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v => M * (C * bracket v ^ (-(p - 1))))
    (Eventually.of_forall fun b => ((h.continuous t x).measurable.mul
      (measurable_scatteringIntegral (by fun_prop) _ hm hm)).aestronglyMeasurable)
    ?_ ((hi.const_mul C).const_mul M) (Eventually.of_forall fun v =>
      tendsto_const_nhds.mul (hq v).2)
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (h.value _) (hc b hb v) (abs_nonneg _) h.nonneg

end Symmetric
end Boltzmann
