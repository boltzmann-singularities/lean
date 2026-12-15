module

public import BoltzmannBlowup.Fluid.Pressure.Basic
public import BoltzmannBlowup.Fluid.Expansion.Multiplication

/-!
# Strongly continuous spatial L² paths

For `sec:regular`, these lemmas transport the Sobolev condition of `eq:NS` through
differentiation in space and the linear operations on components.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure


/-- The spatial L² norm of a scalar function. -/
def size (f : Vel → ℝ) : ℝ := (eLpNorm f 2 volume).toReal

/-- On L² the square of the norm is the integral of the square. -/
theorem sq_size {f : Vel → ℝ} (hf : MemLp f 2 volume) :
    size f ^ 2 = ∫ x, f x ^ 2 := by
  unfold size
  rw [real_eLpNorm_eq hf (by norm_num) (by norm_num)]
  norm_num [Real.norm_eq_abs, ← one_div, ← Real.sqrt_eq_rpow, sq_abs]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- An actual representative of a continuous L² path on a closed slab. -/
structure Path (S : ℝ) (f : Scalar) : Prop where
  /-- All spatial slices are square integrable. -/
  mem : ∀ t ∈ Icc 0 S, MemLp (f t) 2 volume
  /-- Continuity of the path in the L² norm. -/
  limit : ∀ t ∈ Icc 0 S,
    Tendsto (fun r => size (f r - f t)) (𝓝[Icc 0 S] t) (𝓝 0)

variable {S : ℝ} {f g : Scalar}

namespace Path

/-- Change representatives by equality of slices on the slab. -/
theorem congr (hf : Path S f) (he : ∀ t ∈ Icc 0 S, f t = g t) : Path S g where
  mem t ht := he t ht ▸ hf.mem t ht
  limit t ht := by
    apply (hf.limit t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [he t ht, he r hr]

/-- Strong continuity implies continuity of the L² norm. -/
theorem continuous_size (hf : Path S f) : ContinuousOn (fun r => size (f r)) (Icc 0 S) := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf.limit t ht)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hm := hf.mem t ht
  have hn := hf.mem r hr
  have h₁ := real_eLpNorm_add_le (by norm_num) (hn.sub hm) hm
  have h₂ := real_eLpNorm_add_le (by norm_num) (hm.sub hn) hn
  rw [sub_add_cancel] at h₁
  rw [sub_add_cancel, ← neg_sub (f r) (f t), eLpNorm_neg] at h₂
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr h₁, sub_le_iff_le_add.mpr h₂⟩

/-- Uniform bound by compactness in time. -/
theorem bound (hf : Path S f) : ∃ C : ℝ, ∀ t ∈ Icc 0 S, size (f t) ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuous_size.pow 2)
  exact ⟨C, fun t ht => (Real.le_norm_self _).trans (hC t ht)⟩

/-- Addition in the space of continuous paths. -/
theorem add (hf : Path S f) (hg : Path S g) : Path S (f + g) where
  mem t ht := (hf.mem t ht).add (hg.mem t ht)
  limit t ht := by
    have h := (hf.limit t ht).add (hg.limit t ht)
    rw [zero_add] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Pi.add_apply, add_sub_add_comm]
    exact real_eLpNorm_add_le (by norm_num)
      ((hf.mem r hr).sub (hf.mem t ht)) ((hg.mem r hr).sub (hg.mem t ht))

/-- Multiplication by a constant. -/
theorem scale (hf : Path S f) (a : ℝ) : Path S (a • f) where
  mem t ht := (hf.mem t ht).const_smul a
  limit t ht := by
    simpa only [size, Pi.smul_apply, ← smul_sub, eLpNorm_const_smul,
      ENNReal.toReal_mul, toReal_eNorm, mul_zero] using (hf.limit t ht).const_mul ‖a‖

end Path

end BoltzmannBlowup.Fluid.Pressure

namespace BoltzmannBlowup.Fluid.SobolevSlab

open Pressure

variable {S : ℝ} {f g : Scalar}

/-- Every spatial derivative is a continuous L² path. -/
theorem path (hf : SobolevSlab S f) (l : List Idx) : Path S (jet l f) :=
  ⟨hf.mem l, hf.limit l⟩

/-- The class is closed under a spatial derivative of any order. -/
theorem spatial (hf : SobolevSlab S f) (l : List Idx) : SobolevSlab S (jet l f) where
  smooth t ht := smooth_xDeriv (hf.smooth t ht) l
  mem k := by
    simpa only [jet, Expansion.xDeriv_append] using hf.mem (k ++ l)
  limit k := by
    simpa only [jet, Expansion.xDeriv_append] using hf.limit (k ++ l)

/-- A single coordinate derivative of a Sobolev path. -/
theorem coord (hf : SobolevSlab S f) (i : Idx) : SobolevSlab S (dx i f) :=
  hf.spatial [i]

/-- A convenient constructor using paths. -/
theorem of_paths (hs : ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (f t))
    (hp : ∀ l, Path S (jet l f)) : SobolevSlab S f :=
  ⟨hs, fun l => (hp l).mem, fun l => (hp l).limit⟩

/-- Addition preserves all spatial Sobolev orders. -/
theorem add (hf : SobolevSlab S f) (hg : SobolevSlab S g) : SobolevSlab S (f + g) := by
  refine of_paths (fun t ht => (hf.smooth t ht).add (hg.smooth t ht)) fun l =>
    ((hf.path l).add (hg.path l)).congr fun t ht => ?_
  exact (Expansion.coordinate_add (hf.smooth t ht) (hg.smooth t ht) l).symm

/-- Multiplication by a scalar preserves all spatial Sobolev orders. -/
theorem scale (hf : SobolevSlab S f) (a : ℝ) : SobolevSlab S (a • f) := by
  refine of_paths (fun t ht => (contDiff_const (c := a)).mul (hf.smooth t ht)) fun l =>
    ((hf.path l).scale a).congr fun t ht => ?_
  exact (Expansion.coordinate_scale (hf.smooth t ht) l a).symm

/-- Subtraction preserves all spatial Sobolev orders. -/
theorem sub (hf : SobolevSlab S f) (hg : SobolevSlab S g) : SobolevSlab S (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.scale (-1))

/-- Summation over three coordinate directions. -/
theorem sum {F : Idx → Scalar} (h : ∀ i, SobolevSlab S (F i)) :
    SobolevSlab S (∑ i, F i) := by
  rw [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end BoltzmannBlowup.Fluid.SobolevSlab
