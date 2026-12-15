module

public import BoltzmannBlowup.Fluid.LerayEntropy.Static
public import BoltzmannBlowup.Fluid.LerayEntropy.PairCost
public import BoltzmannBlowup.Fluid.Renormalized.Normalizers
public import BoltzmannBlowup.Fluid.GainCompact.Angle

/-!
# The static kinetic balance integrated in velocity

In Remark 4 of `sec:conclude`, the static balance is first evaluated
at a space-time point of finite velocity mass and finite production.
Both renormalizations use the same decomposition.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Expansion
open Pressure (D)

variable {ε t : ℝ} {F : Gas} {x : Vel} {ψ W : Vel → ℝ} {β γ : ℝ → ℝ}

/-- A smooth compactly supported test admits a uniform positive absolute bound. -/
theorem Korn.Kernel.bound_abs (hw : Korn.Kernel W) :
    ∃ B > (0:ℝ), ∀ x, |W x| ≤ B := by
  obtain ⟨B,hB⟩ := hw.compact.exists_bound_of_continuous hw.smooth.continuous
  exact ⟨max B 1, by positivity, fun x => (hB x).trans (le_max_left ..)⟩

/-- Multiplication of a smooth compact test by one coordinate. -/
theorem Korn.Kernel.coord (hw : Korn.Kernel W) (i : Fin 3) :
    Korn.Kernel (fun v => v i * W v) :=
  ⟨(EuclideanSpace.proj i : Vel →L[ℝ] ℝ).contDiff.mul hw.smooth,
    hw.compact.mul_left (f := fun v => v i)⟩

/-- Square integrability of the test. -/
theorem Korn.Kernel.memLp (hw : Korn.Kernel W) :
    MemLp W 2 volume :=
  hw.smooth.continuous.memLp_of_hasCompactSupport hw.compact

/-- Multiplication by the test preserves absolute integrability. -/
theorem Korn.Kernel.mul_int (hw : Korn.Kernel W) {f : Vel → ℝ}
    (hf : Integrable f) : Integrable (fun x => f x * W x) := by
  obtain ⟨B,_,hB⟩ := hw.bound_abs
  exact hf.mul_bdd hw.smooth.continuous.aestronglyMeasurable (ae_of_all _ hB)

namespace Leading.Fiber

variable (h : Fiber ε F t x)
include h

/-- Integrability of the normalized density. -/
theorem normalized_int (hb : Renormalized.Normalizer β γ) (hm : Measurable β) :
    Integrable (fun v => Renormalized.normalized β F t (x,v)) := by
  obtain ⟨B,_,hB⟩ := hb.bounded.growth
  have hn := continuous_M.measurable
  refine ((h.finite.add integrable_M).const_mul B).mono'
    (hn.mul (hm.comp (h.meas.div hn))).aestronglyMeasurable ?_
  filter_upwards [h.nonneg] with v hv
  exact hB v _ hv

/-- Integrability of the normalized collision source. -/
theorem source_int (hb : Renormalized.Normalizer β γ) (hm : Measurable γ) :
    Integrable (fun v => Renormalized.source γ F t (x,v)) := by
  obtain ⟨B,_,hB⟩ := hb.bounded.bound
  have hi : Integrable (Q (F t x) (F t x)) := by
    rw [show Q (F t x) (F t x) =
      fun v => Qplus (F t x) (F t x) v - F t x v * mass (F t x) from funext (Mild.Q_self _)]
    exact (GainCompact.integrable_gain h.finite h.finite).sub (h.finite.mul_const _)
  refine hi.bdd_mul (hm.comp (h.meas.div continuous_M.measurable)).aestronglyMeasurable
    (c := B) ?_
  filter_upwards [h.nonneg] with v hv
  exact hB _ (div_nonneg hv (M_pos _).le)

/-- For a separated test the streaming part has three spatial derivatives and the source
part pairs directly with the test. Each velocity integral is absolutely convergent. -/
theorem integrated (hb : Renormalized.Normalizer β γ)
    (hm : Measurable β) (hn : Measurable γ) (ψ : Vel → ℝ) (hw : Korn.Kernel W) :
    (∫ v, change ε β γ F ψ W t (x,v)) =
      (∑ i, D i ψ x * ∫ v, Renormalized.normalized β F t (x,v) / ε * (v i * W v)) +
        ψ x * ∫ v, (ε^2)⁻¹ * Renormalized.source γ F t (x,v) * W v := by
  let A (i : Fin 3) (v : Vel) := D i ψ x *
    (Renormalized.normalized β F t (x,v) / ε * (v i * W v))
  let B (v : Vel) := ψ x * ((ε^2)⁻¹ * Renormalized.source γ F t (x,v) * W v)
  have hA (i) (_ : i ∈ Finset.univ) : Integrable (A i) :=
    ((hw.coord i).mul_int ((h.normalized_int hb hm).div_const ε)).const_mul _
  have hB : Integrable B :=
    (hw.mul_int ((h.source_int hb hn).const_mul _)).const_mul _
  have he (v : Vel) : change ε β γ F ψ W t (x,v) = (∑ i, A i v) + B v := by
    simp only [change,streaming,Finset.mul_sum,A,B]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => by ring)) (by ring)
  simp_rw [he]
  rw [integral_add (integrable_finsetSum _ hA) hB,integral_finsetSum _ hA]
  simp only [A,B,integral_const_mul]

end Leading.Fiber

end BoltzmannBlowup.Fluid.LerayEntropy
