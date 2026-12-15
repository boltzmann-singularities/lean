module

public import BoltzmannBlowup.Fluid.UniformPerturb.Increments

/-!
# Velocity integrals of spatial increments

The same comparison threshold for `eq:control` yields one Lipschitz
constant after velocity integration of the gain and density.
The absolute velocity integral controls the increments needed in
`eq:integrated` before taking derivative limits.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}

/-- A single coefficient for all velocity bounds of the solution, independent
of the choice of its preparation and of the particular two spatial points. -/
theorem terms (hB : 0 < B) (hA : B ≤ A) (hk : Perturb.Kernel ε T U C) :
    ∃ K > (0:ℝ), ∀ {F}, SpatialBound ε T U B A F → Terms T U K F ∧
      (T ≤ U → Moments.IncrementMass T K F) := by
  have ha := hB.trans_le hA
  have hc := hk.pos
  let K := B*C + 2*A*C + 514*A*B*C
  have hv : B*C ≤ K := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    (by positivity)
  have hm : 2*A*C ≤ K := le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity))
    (by positivity)
  have hp : 514*A*B*C ≤ K := le_add_of_nonneg_left (by positivity)
  have hK : 0 < K := (mul_pos hB hc).trans_le hv
  have hmass {t : ℝ} (ht : t ∈ regularTimes T U) {x y : Vel} {f g : Vel → ℝ}
      (hi : Increment ε T t B (A * ‖y-x‖) x y f g) :
      IntegralBound volume (fun v => f v - g v) (K * timeWeight T t * ‖y-x‖) := by
    have hx := hk.number t ht x
    have hy := hk.number t ht y
    refine ((hx.add hy (weight_measurable ..)).dom hi.factor hi.diff).enlarge ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (timeWeight_nonneg ..)) (norm_nonneg _))
  refine ⟨K,hK,?_⟩
  intro F h
  have hvalue (t) (ht : t ∈ regularTimes T U) (x) :
      Integrable (F t x) ∧ |rho F t x| ≤ K * timeWeight T t := by
    have hs := (h.inc t ht.1 x x).left
    obtain ⟨hi,he⟩ := hs.mass_bound hB.le ((hk.number _ ht x).mono
      (fun v => (abs_of_pos (Gain.envelope_pos ..)).le.trans (envelope_le_weight ..)))
    exact ⟨hi,he.trans ((mul_assoc ..).symm.le.trans
      (mul_le_mul_of_nonneg_right hv (timeWeight_nonneg ..)))⟩
  refine ⟨⟨hK,fun t ht x => (hvalue t ht x).2,?_,?_⟩,?_⟩
  · intro t ht x y
    rw [rho,rho,mass,mass,← integral_sub (hvalue t ht x).1 (hvalue t ht y).1]
    exact (hmass ht (h.inc t ht.1 x y)).abs_le
  · intro t ht x y v
    refine (hk.plus ht (h.inc t ht.1 x y) v).trans ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (timeWeight_nonneg ..)) (norm_nonneg _)) (tail_pos v).le)
  · intro hU i r hr t ht x
    have ht' : t ∈ regularTimes T U := ⟨⟨ht.1,ht.2.le.trans hU⟩,ht.2.ne⟩
    have hi := h.inc t ht'.1 (x + r • axis i) x
    have hb := hmass ht' hi
    have hh : ‖x - (x + r • axis i)‖ = r := by
      rw [norm_sub_rev,add_sub_cancel_left,norm_smul_of_nonneg hr.le]
      simp [axis]
    rw [hh,mul_comm _ r,← mul_assoc] at hb
    have hmeas : Measurable (Moments.increment i r F t x) := hi.left.measurable.sub hi.right.measurable
    exact Moments.VBound.zero hmeas (hb.integrable hmeas) hb.integral_abs_le

/-- Uniform velocity and translation bounds for all regular background gases
in the family. -/
theorem Family.background (h : Family ε T U B D G) :
    ∃ E > (0:ℝ), ∀ a ∈ Regular.parameters ε,
      SpatialBound ε T U E E (G a) ∧ ∀ t ∈ Icc 0 U, ∀ x y v,
        |G a t x v| ≤ E * tail v ∧ |G a t x v - G a t y v| ≤ E * ‖y-x‖ * tail v := by
  obtain ⟨E,hE,he⟩ := regular_bounds h.regular
  have hpow (v) : bracket v ^ (-(9:ℝ)/2) ≤ tail v := by
    rw [tail,neg_div,neg_div]
    exact decay_mono (by norm_num) _
  refine ⟨E,hE,?_⟩
  intro a ha
  have hs (t) (ht : t ∈ Icc 0 U) (x) : Slice ε T t E x (G a t x) := by
    refine ⟨(show Mild.Joint (Icc 0 U) (G a) from
      (h.regular.smooth _ ha).continuousOn).measurable ht x,
      fun v => (h.regular.positive _ ha _ ht _ v).le,fun v => ?_⟩
    exact (le_abs_self _).trans ((he _ ha _ ht x v).1.trans
      (mul_le_mul_of_nonneg_left (power_le_envelope ..) hE.le))
  have hl (t) (ht : t ∈ Icc 0 U) (x y v) :
      |G a t x v - G a t y v| ≤ E * ‖y-x‖ * tail v := by
    have hd := spatial_differentiable ((h.regular.phase _ ha _ ht).differentiable (by simp)) v
    have hh := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => (he _ ha _ ht z v).2) (mem_univ x) (mem_univ y)
    rw [Real.norm_eq_abs, abs_sub_comm] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow v) hE.le) (norm_nonneg _)).trans_eq (by ring))
  refine ⟨⟨hE,le_rfl,fun t ht x y =>
    ⟨hE.le,le_rfl,hs _ ht x,hs _ ht y, fun v => ?_⟩⟩,
      fun t ht x y v => ⟨(he _ ha _ ht x v).1.trans (mul_le_mul_of_nonneg_left (hpow v) hE.le),
        hl t ht x y v⟩⟩
  exact (hl _ ht x y v).trans (mul_le_mul_of_nonneg_left
    ((tail_le ..).trans (le_add_of_nonneg_right (weight_pos ..).le)) (by positivity))

/-- One set of bounds on the terms entering the signed remainder source. -/
theorem Family.remainder (h : Family ε T U B D G) (hk : Perturb.Kernel ε T U C)
    (hA : B ≤ A) : ∃ L J K, ∀ {a H F}, Member ε T U B D G a H F →
      SpatialBound ε T U B A F → RemainderData ε T U L J K (G a) H F := by
  obtain ⟨E,hE,he⟩ := h.background
  obtain ⟨J,_,hj⟩ := terms h.radius hA hk
  obtain ⟨K,_,hκ⟩ := terms hE le_rfl hk
  obtain ⟨_,hk'⟩ := kernel_bounds h.knudsen h.focus.le h.upper
  have hB := h.radius
  have hD := h.size
  let L := 1 + E + B*D
  have hL : 1 ≤ L := le_add_of_le_of_nonneg (le_add_of_nonneg_right hE.le) (by positivity)
  have hl : E ≤ L := le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine ⟨L,J,K,?_⟩
  rintro a H F ⟨ha,c,δ,d,hδ,hδD,_,hf⟩ hs
  obtain ⟨hg,hr⟩ := he a ha
  obtain ⟨_,_,_,hp⟩ := remainder_data h.regular ha hf hδ hk hk' hs
  refine ⟨hL,(hj hs).1,(hκ hg).1,fun t ht x v => ?_,fun t ht x y v => ?_,hp.source⟩
  · have hd : B * δ ≤ L := (mul_le_mul_of_nonneg_left hδD hB.le).trans
      (le_add_of_nonneg_left (by positivity))
    exact (remainder_tail hf hB.le hδ ht x v).trans (mul_le_mul_of_nonneg_right hd (tail_pos _).le)
  · exact ⟨(hr _ ht x y v).1.trans (mul_le_mul_of_nonneg_right hl (tail_pos _).le),
      (hr _ ht x y v).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl (norm_nonneg _)) (tail_pos _).le)⟩

end BoltzmannBlowup.Fluid.UniformPerturb
