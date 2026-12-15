module

public import BoltzmannBlowup.Fluid.LerayEntropy.WeakOps

/-!
# Linearity and uniqueness for weak L² limits

In Remark 4 of `sec:conclude` we pass the linear relation between
stress and velocity gradients to the weak limits. Both testing and
the uniqueness assertion work with measurable representatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

namespace Weak

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f g : ℕ → X → ℝ} {u v : X → ℝ}

/-- The sum of two weakly convergent sequences converges weakly. -/
theorem add (hf : Weak μ f u) (hg : Weak μ g v) :
    Weak μ (fun n x => f n x + g n x) (fun x => u x + v x) := by
  refine ⟨fun n => (hf.seq n).add (hg.seq n),hf.limit.add hg.limit,fun ψ hψ => ?_⟩
  have h {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      (∫ x, (a x + b x) * ψ x ∂μ) =
        (∫ x, a x * ψ x ∂μ) + ∫ x, b x * ψ x ∂μ := by
    simp_rw [add_mul]
    exact integral_add (ha.integrable_mul hψ) (hb.integrable_mul hψ)
  simp_rw [h hf.limit hg.limit,h (hf.seq _) (hg.seq _)]
  exact (hf.test _ hψ).add (hg.test _ hψ)

/-- Scaling a weakly convergent sequence. -/
theorem scale (hf : Weak μ f u) (a : ℝ) :
    Weak μ (fun n x => a * f n x) (fun x => a * u x) :=
  hf.mul measurable_const (ae_of_all _ fun _ => (le_refl |a|))

/-- Weak limits are unique up to almost everywhere equality. -/
theorem unique (hf : Weak μ f u) (hg : Weak μ f v) : u =ᵐ[μ] v := by
  let d (x) := u x - v x
  have hd : MemLp d 2 μ := hf.limit.sub hg.limit
  have he := tendsto_nhds_unique (hf.test d hd) (hg.test d hd)
  have hz : (∫ x, d x ^ 2 ∂μ) = 0 := by
    simp_rw [show ∀ x, d x ^ 2 = u x * d x - v x * d x from
      fun x => by rw [← sub_mul]; exact sq _]
    exact (integral_sub (hf.limit.integrable_mul hd) (hg.limit.integrable_mul hd)).trans
      (sub_eq_zero.mpr he)
  have hh := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hd.integrable_sq).mp hz
  exact hh.mono fun x hx => sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end Weak

end BoltzmannBlowup.Fluid.LerayEntropy
