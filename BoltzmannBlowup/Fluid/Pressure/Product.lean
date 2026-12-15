module

public import BoltzmannBlowup.Fluid.Pressure.Embedding

/-!
# Multiplication of smooth Sobolev paths

The tensor square of the NS velocity and its time derivative have
spatial derivatives uniformly in L¹ as well as L². These are the
source terms for reconstructing the pressure of `eq:NS` for `sec:regular`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

variable {S : ℝ} {f g : Scalar}

/-- A uniform L¹ bound without spatial derivatives. -/
def UniformL1 (S : ℝ) (f : Scalar) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S,
    Integrable (f t) ∧ (∫ x, ‖f t x‖) ≤ B

/-- Add two uniformly integrable families. -/
theorem UniformL1.add (hf : UniformL1 S f) (hg : UniformL1 S g) :
    UniformL1 S (f + g) := by
  obtain ⟨B, hB, hb⟩ := hf
  obtain ⟨C, hC, hc⟩ := hg
  refine ⟨B+C, add_nonneg hB hC, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := hb t ht
  obtain ⟨hj, hj'⟩ := hc t ht
  refine ⟨hi.add hj, (integral_mono (hi.add hj).norm (hi.norm.add hj.norm)
    (fun x => norm_add_le (f t x) (g t x))).trans ?_⟩
  simp only [Pi.add_apply, integral_add hi.norm hj.norm]
  exact add_le_add hi' hj'

/-- Transfer bounds between equal representatives. -/
theorem UniformL1.congr (hf : UniformL1 S f) (he : ∀ t ∈ Icc 0 S, f t = g t) :
    UniformL1 S g := by
  obtain ⟨B, hB, hb⟩ := hf
  exact ⟨B, hB, fun t ht => he t ht ▸ hb t ht⟩

/-- Uniform L¹ and continuous L² for all spatial derivatives of a field. -/
structure Source (S : ℝ) (f : Scalar) : Prop extends SobolevSlab S f where
  /-- L¹ bound at each spatial order. -/
  one : ∀ l, UniformL1 S (jet l f)

/-- Sums of sources are sources. -/
theorem Source.add (hf : Source S f) (hg : Source S g) : Source S (f + g) :=
  ⟨hf.toSobolevSlab.add hg.toSobolevSlab, fun l =>
    ((hf.one l).add (hg.one l)).congr fun t ht =>
      (Expansion.coordinate_add (hf.smooth t ht) (hg.smooth t ht) l).symm⟩

/-- Every spatial derivative is again a source. -/
theorem Source.spatial (hf : Source S f) (l : List Idx) : Source S (jet l f) := by
  refine ⟨hf.toSobolevSlab.spatial l, fun k => ?_⟩
  exact (hf.one (k ++ l)).congr fun t _ => Expansion.xDeriv_append k l (f t)

/-- A single coordinate derivative of a source. -/
theorem Source.coord (hf : Source S f) (i : Idx) : Source S (dx i f) :=
  hf.spatial [i]

private theorem mul_bound {u v : Vel → ℝ} {B : ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hB : 0 ≤ B) (hb : ∀ x, |v x| ≤ B) :
    MemLp (u * v) 2 volume ∧ size (u * v) ≤ B * size u := by
  have hm := hu.aestronglyMeasurable.mul hv.aestronglyMeasurable
  have h (x : Vel) : ‖(u * v) x‖ ≤ ‖(B • u) x‖ := by
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg hB]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
  refine ⟨(hu.const_smul B).mono hm (ae_of_all _ h),
    (real_eLpNorm_mono hm (hu.const_smul B) h).trans_eq ?_⟩
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_of_nonneg hB]
  rfl

private theorem mul_path (hf : SobolevSlab S f) (hg : SobolevSlab S g) : Path S (f * g) := by
  obtain ⟨A, hA, ha⟩ := hf.bounded
  obtain ⟨B, hB, hb⟩ := hg.bounded
  have hm : ∀ t ∈ Icc 0 S, MemLp (f t) 2 volume := hf.mem []
  have hn : ∀ t ∈ Icc 0 S, MemLp (g t) 2 volume := hg.mem []
  refine ⟨fun t ht => (mul_bound (hm t ht) (hn t ht) hB (hb t ht)).1, fun t ht => ?_⟩
  have h := (((hf.path []).limit t ht).const_mul B).add (((hg.path []).limit t ht).const_mul A)
  rw [mul_zero, mul_zero, zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨hp, hp'⟩ := mul_bound ((hm r hr).sub (hm t ht)) (hn r hr) hB (hb r hr)
  obtain ⟨hq, hq'⟩ := mul_bound ((hn r hr).sub (hn t ht)) (hm t ht) hA (ha t ht)
  rw [show (f*g) r - (f*g) t = (f r - f t) * g r + (g r - g t) * f t by
    simp only [Pi.mul_apply]; ring]
  exact (real_eLpNorm_add_le (by norm_num) hp hq).trans (add_le_add hp' hq')

private theorem mul_l1 (hf : SobolevSlab S f) (hg : SobolevSlab S g) :
    UniformL1 S (f * g) := by
  obtain ⟨A, hA, ha⟩ := hf.regular.bounds []
  obtain ⟨B, hB, hb⟩ := hg.regular.bounds []
  refine ⟨A+B, add_nonneg hA hB, fun t ht => ?_⟩
  have h₁ : Energy.SquareBound volume (f t) A :=
    ⟨(hf.smooth t ht).continuous.measurable, (ha t ht).2.1, (ha t ht).2.2⟩
  have h₂ : Energy.SquareBound volume (g t) B :=
    ⟨(hg.smooth t ht).continuous.measurable, (hb t ht).2.1, (hb t ht).2.2⟩
  exact ⟨h₁.mul h₂, h₁.integral_norm_mul h₂⟩

/-- Products of smooth Sobolev paths have continuous L² and uniformly
bounded L¹ norms for every derivative. -/
theorem source_mul (hf : SobolevSlab S f) (hg : SobolevSlab S g) : Source S (f * g) := by
  have h (l : List Idx) : Path S (jet l (f * g)) ∧ UniformL1 S (jet l (f * g)) := by
    induction l using List.reverseRecOn generalizing f g with
    | nil => exact ⟨mul_path hf hg, mul_l1 hf hg⟩
    | append_singleton l i ih =>
      obtain ⟨h₁, h₁'⟩ := ih (hf.coord i) hg
      obtain ⟨h₂, h₂'⟩ := ih hf (hg.coord i)
      have he (t : ℝ) (ht : t ∈ Icc 0 S) :
          (jet l (dx i f * g) + jet l (f * dx i g)) t = jet (l ++ [i]) (f * g) t :=
        (Expansion.coordinate_product (hf.smooth t ht) (hg.smooth t ht) l i).symm
      exact ⟨(h₁.add h₂).congr he, (h₁'.add h₂').congr he⟩
  exact ⟨SobolevSlab.of_paths (fun t ht => (hf.smooth t ht).mul (hg.smooth t ht))
    (fun l => (h l).1), fun l => (h l).2⟩

end BoltzmannBlowup.Fluid.Pressure
