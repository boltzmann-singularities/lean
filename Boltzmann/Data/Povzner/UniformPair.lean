module

public import Boltzmann.Data.Povzner.CappedPair

/-!
# Uniform growth rate of spatial and velocity moments

In §5, for `eq:mom` (5.1), the Povzner estimate assigns powers to the collision
partner. The uniform frequency estimates are now integrable in the first particle
after extracting the transported moment and a first velocity moment. The resulting
Gronwall coefficient is independent of both cutoff parameters.

The main estimates are `Slice.partner_frequency`, `Slice.ordered_bound` and
`Slice.uniform_rate`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Filter Set

/-- Ordered part of the symmetric pair estimate. -/
def orderedPair (a : ℝ → ℝ) (f : Vel → Vel → ℝ) (d : Mode)
    (n : ℕ) (t : ℝ) (z : Pair) : ℝ :=
  pairDensity a f z * (d.weight t z.1 z.2.1 ^ (2 * n + 4 - d.share) *
    d.weight t z.1 z.2.2 ^ d.share)

/-- Constant in the integral growth estimate, before the time profile. -/
def growth (p γ A : ℝ) (μ : Measure ℝ) (d : Mode) (n : ℕ) : ℝ :=
  angularConst n d.share μ * (A * freqConst p γ * 2)

/-- Nonnegativity of the growth coefficient. -/
theorem growth_nonneg (p γ : ℝ) {A : ℝ} (hA : 0 ≤ A) (μ : Measure ℝ) (d : Mode)
    (n : ℕ) : 0 ≤ growth p γ A μ d n :=
  mul_nonneg (angularConst_nonneg _ _ _)
    (mul_nonneg (mul_nonneg hA (freqConst_nonneg _ _)) (by norm_num))

namespace Slice

variable {p γ j A t : ℝ} {f : Vel → Vel → ℝ} (h : Slice p γ j A t f)
  (d : Mode) (n : ℕ)

include h

/-- The controlled time variable u is at most one. -/
theorem abs_time : |1 - t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [h.time.1, h.time.2]

/-- Partner frequency estimate including the powers assigned by Povzner. -/
theorem partner_frequency (x v : Vel) :
    IntegralBound (fun w => radialApprox γ j ‖v - w‖ *
        (d.weight t x w ^ d.share * f x w))
      (A * freqConst p γ * (1 + bracket v / bracket x ^ 3)) volume := by
  have hm : Measurable (d.weight t x) := by
    unfold Mode.weight gauge bracket
    fun_prop
  refine uniform_frequency h.p_gt h.γ_gt h.γ_le h.j_pos h.abs_time h.amplitude x v
    ((hm.pow_const _).mul (h.measurable_at x))
    (fun w => mul_nonneg (pow_nonneg (d.weight_pos _ _ _).le _) (h.nonneg _ _)) ?_
  intro w
  apply (mul_le_mul_of_nonneg_left (h.bound x w) (pow_nonneg (d.weight_pos _ _ _).le _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (d.partner p t x w) h.amplitude

/-- Uniform bound on the w integral of the ordered part. -/
theorem ordered_fiber (ht : t ≠ 1) (x v : Vel) :
    IntegralBound (fun w => orderedPair (radialApprox γ j) f d n t (x, v, w))
      (A * freqConst p γ * (2 * momentRate n t) *
        (d.test n t x v * f x v + bracket v * f x v)) volume := by
  have hf := h.nonneg x v
  have hi := (h.partner_frequency d x v).const_mul
    (mul_nonneg (pow_nonneg (d.weight_pos t x v).le (2 * n + 4 - d.share)) hf)
  have hh := mul_le_mul_of_nonneg_left (d.factor n h.abs_time ht x v)
    (mul_nonneg (mul_nonneg h.amplitude (freqConst_nonneg p γ)) hf)
  have he (w : Vel) : orderedPair (radialApprox γ j) f d n t (x, v, w) =
      d.weight t x v ^ (2 * n + 4 - d.share) * f x v *
      (radialApprox γ j ‖v - w‖ * (d.weight t x w ^ d.share * f x w)) := by
    simp only [orderedPair, pairDensity]
    ring
  simp_rw [he]
  exact hi.trans (by linarith only [hh])

/-- Uniform bound on the ordered triple integral. -/
theorem ordered_bound (ht : t ≠ 1)
    (hi : Integrable (fun z : Vel × Vel => d.test n t z.1 z.2 * f z.1 z.2)) :
    IntegralBound (orderedPair (radialApprox γ j) f d n t)
      (A * freqConst p γ * (2 * momentRate n t) *
        (pairing f (d.test n t) + A * weightMass (p - 1))) volume := by
  have hm : Measurable (orderedPair (radialApprox γ j) f d n t) :=
    (measurable_pairDensity (measurable_radial _ _) h.measurable).mul
      ((((d.measurable_weight t).comp (measurable_fst.prodMk measurable_snd.fst)).pow_const
          (2 * n + 4 - d.share)).mul
        (((d.measurable_weight t).comp (measurable_fst.prodMk measurable_snd.snd)).pow_const
          d.share))
  have hn (z : Pair) : 0 ≤ orderedPair (radialApprox γ j) f d n t z :=
    mul_nonneg (h.pair_nonneg _) (mul_nonneg (pow_nonneg (d.weight_pos t _ _).le _)
      (pow_nonneg (d.weight_pos t _ _).le _))
  have hC : 0 ≤ A * freqConst p γ * (2 * momentRate n t) :=
    mul_nonneg (mul_nonneg h.amplitude (freqConst_nonneg _ _))
      (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_momentRate n t)))
  have hh := pair_bound hm hn ((hi.add h.first.integrable).const_mul
    (A * freqConst p γ * (2 * momentRate n t))) (h.ordered_fiber d n ht)
  apply hh.trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [integral_add' hi h.first.integrable]
  exact add_le_add le_rfl h.first.le

/-- The full pair rate at a regularised kernel admits a bound independent
of that regularisation. The true angular measure need only have finite
quadratic moment. -/
theorem uniform_rate (ht : t ≠ 1)
    (hi : Integrable (fun z : Vel × Vel => d.test n t z.1 z.2 * f z.1 z.2))
    {μ ν : Measure ℝ} [IsFiniteMeasure ν] (hμ : Integrable (fun ρ : ℝ => ρ ^ 2) μ)
    (hν : ν ≤ μ) :
    pairRate (radialApprox γ j) ν f (d.test n t) ≤
      growth p γ A μ d n * momentRate n t *
        (pairing f (d.test n t) + A * weightMass (p - 1)) := by
  have hb := (h.ordered_bound d n ht hi).const_mul (angularConst_nonneg n d.share μ)
  apply le_trans _ (hb.le.trans_eq (by unfold growth; ring))
  apply symmetric_le (h.integrable_test_pair ν d n hi) hb.integrable
  intro z
  have hJ := angularJump_le n d.share (d.share_le n) (d.shift z.1)
    z.2.1 z.2.2 (d.scale t) hμ hν
  apply (mul_le_mul_of_nonneg_left hJ (h.pair_nonneg z)).trans_eq
  simp only [orderedPair, pairDensity_flip, splitProduct, Mode.weight]
  change _ = _ + angularConst n d.share μ * (pairDensity (radialApprox γ j) f z *
    (gauge (d.shift z.1) (d.scale t) z.2.2 ^ (2 * n + 4 - d.share) *
      gauge (d.shift z.1) (d.scale t) z.2.1 ^ d.share))
  ring

end Slice
end Boltzmann.Povzner
