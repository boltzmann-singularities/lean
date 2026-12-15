module

public import BoltzmannBlowup.Fluid.Current.Output
public import BoltzmannBlowup.Fluid.Conclusion.Rate
public import BoltzmannBlowup.Fluid.Space.Sobolev

/-!
# Transfer of the prescribed profile to the full current

For `eq:match` in §6, Sobolev's inequality bounds the X norm of the
current error. Under the focusing rescaling this norm gains the
factor √ℓ. The remaining multiplier on the free pulse tends to one,
and the rescaled free current stays bounded by profile compactness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open Perturb

private theorem compare_scaled {u v w : Vel → Vel} {a r : ℝ}
    (hr : 0 < r) (hu : MemX (u - a • v)) (hv : MemX v) (hw : MemX w) :
    xNorm (rescale r (u - w)) ≤
      Real.sqrt r * xNorm (u - a • v) + |a - 1| * xNorm (rescale r v) +
        xNorm (rescale r (v - w)) := by
  have he : u - w = (u - a • v + (a - 1) • v) + (v - w) := by
    rw [sub_smul, one_smul]
    abel
  have hs := hv.smul (a - 1)
  have hd := hv.sub hw
  rw [he, xNorm_rescale ((hu.add hs).add hd) hr, xNorm_rescale hv hr,
    xNorm_rescale hd hr]
  refine (mul_le_mul_of_nonneg_left (xNorm_add_le (hu.add hs) hd)
    (Real.sqrt_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (xNorm_add_le hu hs) le_rfl) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [xNorm_smul _ hv]
  ring

/-- The compensation remaining on the free term tends to one. -/
theorem leading_limit (ε T : ℝ) :
    Tendsto (leading ε T) (𝓝[<] T) (𝓝 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  simpa only [show leading ε T T = 1 by simp [leading]] using
    (show Continuous (leading ε T) by unfold leading; fun_prop).tendsto T

/-- A uniform gradient bound on the error suffices to transfer the free
matching to the full, unprojected current. -/
theorem matching_of_free {ε T D : ℝ} {u : Field} {H F : Gas}
    (hT : 0 < T) (hu : Profile T u)
    (hmem : ∀ t ∈ Ico 0 T, MemX (current ε H t))
    (hlim : Tendsto (fun t => xNorm (rescale (ell T t) (current ε H t - u t))) (𝓝[<] T) (𝓝 0))
    (he : ∀ t ∈ Ico 0 T,
      MemX (current ε F t - leading ε T t • current ε H t) ∧
      gradNorm (current ε F t - leading ε T t • current ε H t) ≤ D) :
    Tendsto (fun t => xNorm (rescale (ell T t) (current ε F t - u t)))
      (𝓝[<] T) (𝓝 0) := by
  obtain ⟨K, hK, hk⟩ := sobolev_X
  obtain ⟨A, _, ha⟩ := hu.asymptotic_bound (J := current ε H) hT
    hmem hlim
  have h₁ : Tendsto (fun t => Real.sqrt (ell T t)) (𝓝[<] T) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [ell, sub_self, Real.sqrt_zero] using
      (show Continuous (fun t => Real.sqrt (ell T t)) by unfold ell; fun_prop).tendsto T
  have h₂ : Tendsto (fun t => |leading ε T t - 1|) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self, abs_zero] using ((leading_limit ε T).sub_const 1).abs
  have ht := ((h₁.mul_const (K * D)).add (h₂.mul_const A)).add hlim
  simp only [zero_mul, zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => xNorm_nonneg _) ?_ ht
  filter_upwards [eventually_before hT, ha] with t ht hb
  have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  obtain ⟨hm, hd⟩ := he t ht
  refine (compare_scaled hr hm (hmem t ht) (hu.mem t ht)).trans ?_
  have hl := (hk _ hm).trans (mul_le_mul_of_nonneg_left hd hK.le)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))) le_rfl

/-- A uniform gradient bound on the error suffices to transfer the free
matching to the full, unprojected current. -/
theorem matching {ε T δ D : ℝ} {u : Field} {d : Bool} {H F : Gas}
    (hT : 0 < T) (hu : Profile T u) (hh : Pulse.Output ε T u d δ H)
    (he : ∀ t ∈ Ico 0 T,
      MemX (current ε F t - leading ε T t • current ε H t) ∧
      gradNorm (current ε F t - leading ε T t • current ε H t) ≤ D) :
    Tendsto (fun t => xNorm (rescale (ell T t) (current ε F t - u t)))
      (𝓝[<] T) (𝓝 0) :=
  matching_of_free hT hu (fun _ ht => hh.current_mem _ ht.2) hh.matching he

end BoltzmannBlowup.Fluid.Current
