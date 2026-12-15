module

public import BoltzmannBlowup.Fluid.LerayEntropy.Polynomial
public import BoltzmannBlowup.Fluid.LerayMicro.Jump
public import BoltzmannBlowup.Fluid.LerayAveraging.Bounds

/-!
# The limiting fluctuation annihilates the range of the linearized collision operator

The cubic moments in Remark 4 of `sec:conclude` can be evaluated
without identifying the full null space of the collision operator.
Testing an exact quadratic expansion of the jump shows orthogonality
against each explicit polynomial in its range.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

open LerayAveraging (slab)

variable {f g ψ : Vel → ℝ} {B K ε t U C : ℝ} {e : ℕ → ℝ}
    {F : ℕ → Gas} {G h : Gas} {x : Vel} {q : Rate}

private theorem jump_bound (hf : Function.HasTemperateGrowth f) :
    ∃ K > (0:ℝ), SquareBound collisionVolume (jumpTest f) K := by
  have hm := continuous_sqrtM.mul hf.1.continuous
  have hs : Measurable (Spectral.sum (weighted f)) :=
    ((hm.comp continuous_fst).mul (continuous_sqrtM.comp continuous_snd)).measurable.add
      (((continuous_sqrtM.comp continuous_fst).mul (hm.comp continuous_snd)).measurable)
  have hj : Measurable (jumpTest f) :=
    (hs.comp after_preserving.measurable).sub (hs.comp before_preserving.measurable)
  have hi := SquareBound.of_int hj
    (Spectral.jump_memLp (memLp_sqrtM_mul hf)).integrable_sq
  exact ⟨_,add_pos_of_nonneg_of_pos hi.nonneg zero_lt_one,hi.widen (le_add_of_nonneg_right
    zero_le_one)⟩

private theorem nonlinear {H : Vel → ℝ} {J : Pair → ℝ}
    (hh : SquareBound volume H (∫ v, H v ^ 2))
    (hK : 0 < K) (hj : SquareBound collisionVolume J K) :
    |∫ p, jump H H p * J p ∂collisionVolume| ≤
      2 * Real.sqrt K * ∫ v, H v ^ 2 := by
  simp_rw [mul_comm (jump H H _) (J _)]
  have he := LerayAveraging.cauchy hK hj (hh.difference hh)
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hK.le]
  exact he.trans_eq (by ring)

private theorem Fiber.square (h : Fiber ε G t x) :
    SquareBound volume (fluct ε G t x) (∫ v, fluct ε G t x v ^ 2) := by
  have hm : Measurable (fluct ε G t x) :=
    (h.meas.sqrt.sub continuous_sqrtM.measurable).div_const _
  exact .of_int hm h.phase.integrable_sq

private theorem Fiber.range (h : Fiber ε G t x) (ha : LinearAction f g)
    (hK : 0 < K) (hj : SquareBound collisionVolume (jumpTest f) K)
    (hB : ∀ x, |ψ x| ≤ B) :
    |4 * probe volume (fluct ε G) ψ (weighted g) (t,x) -
      ε * probe collisionVolume (rate ε G) ψ (jumpTest f) (t,x)| ≤
      ε * (B * (2 * Real.sqrt K)) * (∫ v, fluct ε G t x v ^ 2) := by
  have hd := h.square.difference h.square
  let u := fluct ε G t x
  let r := rate ε G t x
  let J := jumpTest f
  have he : 4 * (∫ v, u v * weighted g v) =
      ε * ((∫ p, r p * J p ∂collisionVolume) -
        (∫ p, jump u u p * J p ∂collisionVolume)) := by
    have hi : Integrable (fun p => r p * J p) collisionVolume :=
      h.collision.integrable_mul hj.memLp
    have hk : Integrable (fun p => jump u u p * J p) collisionVolume := hd.mul hj
    rw [← linear_pair ha h.phase,← integral_sub hi hk,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [LerayMicro.jump_eq h.pos h.nonneg] with p hp
    change Spectral.jump u p * J p = ε * (r p * J p - jump u u p * J p)
    rw [← sub_mul,← mul_assoc]
    exact congrArg (· * J p) hp
  unfold probe
  rw [mul_left_comm (4:ℝ), he]
  change |ψ x * (ε * (_ - _)) - ε * (ψ x * _)| ≤ _
  rw [mul_sub,mul_sub,mul_left_comm ε (ψ x),sub_right_comm,sub_self,zero_sub,abs_neg,
    mul_left_comm (ψ x),abs_mul,abs_of_pos h.pos,abs_mul]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hB x) (by simpa only [mul_assoc] using nonlinear h.square hK hj)
      (abs_nonneg _) ((abs_nonneg _).trans (hB x))) h.pos.le

/-- Orthogonality of the limit to every polynomial mode in the range that has
a square-integrable Maxwellian weight. -/
theorem range_zero (hc : Convergence e F h q) (hf : Family e F C) (hU : 0 ≤ U)
    (hs : Korn.Kernel ψ) (ha : LinearAction f g) (hg : MemLp (weighted g) 2 volume) :
    (∫ z, probe volume h ψ (weighted g) z ∂slab U) = 0 := by
  obtain ⟨B,hB,hb⟩ := hs.bound_abs
  obtain ⟨K,hK,hk⟩ := jump_bound ha.growth
  have hv := weak_probe (s := fun n => fluct (e n) (F n))
    (hc.phase U hU) hs.memLp hg
  have hw := weak_probe (s := fun n => rate (e n) (F n))
    (hc.pair U hU) hs.memLp hk.memLp
  have hl := (hv.const_mul 4).sub (hf.small.mul hw)
  rw [zero_mul,sub_zero] at hl
  apply (mul_eq_zero.mp (tendsto_nhds_unique hl ?_)).resolve_left (by norm_num)
  let L := B * (2 * Real.sqrt K)
  refine squeeze_zero_norm (a := fun n => e n * L * (U*C)) (fun n => ?_)
    (by simpa only [zero_mul] using (hf.small.mul_const L).mul_const (U*C))
  obtain ⟨hu,hu'⟩ := hf.fluct_window n hU
  have hi := (probe_integral hu hs.memLp hg).1
  have hj := (probe_integral (f := rate (e n) (F n)) ((hc.pair U hU).seq n) hs.memLp hk.memLp).1
  obtain ⟨hd,hd'⟩ := window_integral hu.integrable_sq
  rw [Real.norm_eq_abs,← integral_const_mul,← integral_const_mul]
  refine (test_error (hi.const_mul _) (hj.const_mul _) (hd.const_mul (e n * L)) ?_).trans ?_
  · filter_upwards [LerayMicro.fibre_ae hf n hU] with z hz
    exact hz.range ha hK hk hb
  rw [integral_const_mul,hd']
  have he := hf.positive n
  exact mul_le_mul_of_nonneg_left hu' (by unfold L; positivity)


end BoltzmannBlowup.Fluid.LerayEntropy.Leading
