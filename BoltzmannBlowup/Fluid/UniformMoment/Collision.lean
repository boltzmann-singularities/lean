module

public import BoltzmannBlowup.Fluid.UniformMoment.Source

/-!
# Uniform weighted estimates on the differentiated source

We apply the exact bilinear inequality before `eq:integrated` to every
member of the same family. The time singularity in the source estimate
has the same order as the density majorant, with no second factor of
the time weight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T U C B K t : ℝ} {F G H : Gas}

private theorem fluctuation_local (hK : Mild.KernelBounds ε T U K)
    (hB : 0 ≤ B) (hF : Mild.Solution ε T U B F) (ht : t ∈ Mild.regularTimes T U)
    (x : Vel) :
    VBound 0 ((F t - equilibrium) x) (B * (K * timeWeight T t) + 1) := by
  have he := (weighted_mass hK hB hF.weighted ht x).add (unit_mass.scale (-1))
  simp only [abs_neg, abs_one, one_mul, neg_mul] at he
  rw [Pi.sub_apply, sub_eq_add_neg]
  exact he

/-- Local velocity estimate for a differentiated input. -/
theorem Density.local_moment (h : Density T C F) (hr : Classical.Regularity ε T F)
    (ht : t ∈ Ico 0 T) (i : Fin 3) (x : Vel) :
    VBound 0 (Pulse.dx F i t x) (C * timeWeight T t) :=
  VBound.zero (slice_meas (dx_continuous (hr.phase _ ht) i).measurable x)
    (h.local_mass i _ ht x) ((h.bound i t ht x).1.trans (h.bound i t ht x).2)

namespace Bounds

/-- The exact derivative estimate of Section 5 for the pre-focusing
gas at order 7/4. Both spatial norms are finite and the phase measure
retains the spatial integral of the differentiated collision. -/
theorem source_norm (h : Bounds ε T U C G H F) (hε : 0 < ε) (hT : 0 ≤ T)
    (hTU : T ≤ U) (hU : U ≤ T + 1) (hB : 0 ≤ B) (hF : Mild.Solution ε T U B F)
    (hr : Classical.Regularity ε T F) (ht : t ∈ Ico 0 T) (i : Fin 3) :
    MemLp (absoluteMass (F t - equilibrium)) ∞ volume ∧
    MemLp (derivativeMass F i t) ∞ volume ∧
    Bound (7 / 4) (Pulse.dx (Classical.source F) i t)
      (4 * ((lpNorm (absoluteMass (F t - equilibrium)) ∞ volume + 5) *
        phaseNorm (7 / 4) (Pulse.dx F i t) +
        lpNorm (derivativeMass F i t) ∞ volume * phaseNorm (7 / 4) (F t - equilibrium))) := by
  obtain ⟨K,hK⟩ := Mild.kernel_bounds hε hT hU
  have hu : t ∈ Mild.regularTimes T U := ⟨⟨ht.1,ht.2.le.trans hTU⟩,ht.2.ne⟩
  have ha := fluctuation_local hK hB hF hu
  have hf := (h.phase t hu.1).lower (show (7:ℝ) / 4 ≤ 2 by norm_num)
  exact ⟨(absolute_norm hf ha).1, (h.density.norm hr i ht).1,
    differentiated_norm hε hr ht (by norm_num) (by norm_num) (h.first t ht i).1 hf
      ha (h.density.local_moment hr ht i)⟩

/-- Integrable time majorant with an explicit common coefficient. -/
theorem source_bound (h : Bounds ε T U C G H F) (hε : 0 < ε) (hTU : T ≤ U)
    (hB : 0 ≤ B) (hF : Mild.Solution ε T U B F) (hr : Classical.Regularity ε T F)
    (hK : Mild.KernelBounds ε T U K) (ht : t ∈ Ico 0 T) (i : Fin 3) :
    Bound (7 / 4) (Pulse.dx (Classical.source F) i t)
      (4 * ((B * K + 6) * C + C * C) * timeWeight T t) := by
  have hu : t ∈ Mild.regularTimes T U := ⟨⟨ht.1,ht.2.le.trans hTU⟩,ht.2.ne⟩
  have ha := fluctuation_local hK hB hF hu
  have hb := h.density.local_moment hr ht i
  have hf := (h.phase t hu.1).lower (show (7:ℝ) / 4 ≤ 2 by norm_num)
  refine (differentiated hε hr ht (by norm_num) (by norm_num)
    (h.first t ht i).1 hf (ae_of_all _ ha) (ae_of_all _ hb)).widen ?_
  linarith only [mul_le_mul_of_nonneg_right (Gain.timeWeight_one ht.2.ne) h.pos.le]

end Bounds

end BoltzmannBlowup.Fluid.UniformMoment
