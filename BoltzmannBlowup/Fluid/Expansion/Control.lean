module

public import BoltzmannBlowup.Fluid.Expansion.Multiplication
public import BoltzmannBlowup.Fluid.Energy.Jets
public import BoltzmannBlowup.Fluid.Energy.Restrictions

/-!
# Energy bounds of spatial and velocity tensor products

For §2 (`sec:regular`, `eq:approx`) the spatial coefficients are
multiplied by polynomials times a square root Maxwellian. We pass
from the separate bounds to the comparison space in `controlled_tensor`.
The operations `controlled_scale` and `controlled_add` retain explicit
constants for the small residual terms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular Energy

/-- Attach a square root Maxwellian pointwise in position and time. -/
def liftWeight (F : Gas) : Gas := fun t x => weighted (F t x)

variable {S A B : ℝ} {f g : Gas}

/-- Scaling by a fixed constant multiplies squared norms by its square. -/
theorem controlled_scale (hf : Controlled S f A) (c : ℝ) :
    Controlled S (fun t x v => c * f t x v) (c ^ 2 * A) := by
  let F : Gas := fun t x v => c * f t x v
  have he (l : List Idx) {t : ℝ} (ht : t ∈ Icc 0 S) (x v : Vel) :
      xJet l (F t) x v = c * xJet l (f t) x v :=
    congrFun (coordinate_scale (hf.smooth t ht v) l c) x
  change Controlled S F _
  constructor
  · exact fun t ht v => contDiff_const.mul (hf.smooth t ht v)
  · intro l hl
    exact ((hf.xcont l hl).const_mul c).congr fun p hp => he l hp.1 _ _
  · intro l hl
    obtain ⟨K, hK, hk⟩ := hf.bound l hl
    refine ⟨|c| * K, by positivity, fun t ht x v => ?_⟩
    rw [he l ht, abs_mul]
    exact mul_le_mul_of_nonneg_left (hk t ht x v) (abs_nonneg _)
  · intro l hl t ht x
    simp_rw [he l ht, mul_pow]
    exact (hf.slice l hl t ht x).const_mul _
  · intro l hl t ht
    have hq := (hf.square hl ht).scale c
    have hs : jetSquare l (F t) = fun z => (c * jet l f t z) ^ 2 := by
      funext z
      rw [jetSquare, he l ht]
      rfl
    rw [hs]
    exact ⟨hq.int, hq.le⟩

/-- Addition of two profiles in the comparison space. -/
theorem controlled_add (hf : Controlled S f A) (hg : Controlled S g B) :
    Controlled S (fun t x v => f t x v + g t x v) (2 * (A + B)) := by
  have h := hf.sub (controlled_scale hg (-1))
  have he : f - (fun t x v => -1 * g t x v) = fun t x v => f t x v + g t x v := by
    ext t x v
    simp only [Pi.sub_apply, neg_one_mul, sub_neg_eq_add]
  rwa [he, neg_sq, one_pow, one_mul] at h

/-- The phase bound also controls the squared velocity norm, uniformly in space. -/
theorem controlled_slice (hf : Controlled S f A) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vel) :
    SquareBound volume (f t x) (embedding * (count * A)) :=
  (hf.uniform_slice (l := []) (by simp) ht x).widen
    (mul_le_mul_of_nonneg_left (hf.energy_le ht) embedding_pos.le)

variable {ι : Type*} {u : ι → Scalar} {P : Vel → ℝ}

private theorem tensor_jet (hu : Spatial S u) (P : Vel → ℝ) (a : ι)
    (l : List Idx) {t : ℝ} (ht : t ∈ Icc 0 S) (x v : Vel) :
    xJet l (liftWeight (fun t x v => u a t x * P v) t) x v =
      spatialJet l u a t x * weighted P v := by
  have he : (fun y => liftWeight (fun t x v => u a t x * P v) t y v) =
      fun y => weighted P v * u a t y := by
    funext y
    unfold liftWeight weighted
    ring
  rw [xJet, he, coordinate_scale (hu.smooth a t ht), mul_comm]
  rfl

/-- The energy bounds required in the comparison space follow from the
spatial family estimates and polynomial growth in velocity. -/
theorem controlled_tensor (hu : Spatial S u) (hP : Function.HasTemperateGrowth P) :
    ∃ D, 0 ≤ D ∧ ∀ a, Controlled S (liftWeight (fun t x v => u a t x * P v)) D := by
  let F (a : ι) : Gas := liftWeight (fun t x v => u a t x * P v)
  have hc : Continuous (weighted P) := continuous_sqrtM.mul hP.1.continuous
  obtain ⟨K, hK, hP'⟩ := weighted_bounded hP
  have hi : Integrable (fun v => weighted P v ^ 2) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mp (memLp_sqrtM_mul hP)
  let D := ∫ v, weighted P v ^ 2
  have hv : SquareBound volume (weighted P) D := SquareBound.of_int hc.measurable hi
  choose C hC h using fun l => (hu.bound l).square
  have hD := hv.nonneg
  refine ⟨(∑ l ∈ words 6, C l) * D,
    mul_nonneg (Finset.sum_nonneg fun _ _ => hC _) hD, fun a => ?_⟩
  change Controlled S (F a) _
  constructor
  · exact fun t ht v => contDiff_const.mul ((hu.smooth a t ht).mul contDiff_const)
  · intro l _
    have h₁ := ((hu.bound l).cont a).comp
      (f := fun p : ℝ × Phase => (p.1, p.2.1)) (s := Icc 0 S ×ˢ (univ : Set Phase))
      (by fun_prop) (fun _ hp => ⟨hp.1, trivial⟩)
    have h₂ : Continuous (fun p : ℝ × Phase => weighted P p.2.2) :=
      hc.comp (continuous_snd.comp continuous_snd)
    exact (h₁.mul h₂.continuousOn).congr fun p hp => tensor_jet hu P a l hp.1 _ _
  · intro l _
    obtain ⟨H, hH, hh⟩ := (hu.bound l).sup
    refine ⟨H * K, by positivity, fun t ht x v => ?_⟩
    unfold F
    rw [tensor_jet hu P a l ht, abs_mul]
    exact mul_le_mul (hh a t ht x) (hP' v) (abs_nonneg _) hH
  · intro l _ t ht x
    unfold F
    simp_rw [tensor_jet hu P a l ht, mul_pow]
    exact hi.const_mul _
  · intro l hl t ht
    have hq := (h l a t ht).tensor hv
    have he : jetSquare l (F a t) = fun z => (spatialJet l u a t z.1 * weighted P z.2) ^ 2 := by
      funext z
      unfold jetSquare F
      rw [tensor_jet hu P a l ht]
    rw [he]
    exact ⟨hq.int, hq.le.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun i _ => hC i) (mem_words.mpr hl)) hD)⟩

end BoltzmannBlowup.Fluid.Expansion
