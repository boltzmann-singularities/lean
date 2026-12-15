module

public import BoltzmannBlowup.Fluid.LerayAveraging.Compact

/-!
# Local convergence of quadratic velocity products

In the momentum equation of Remark 4 (`sec:conclude`), the convective
flux involves products of velocity components. Split their difference
into two terms, each containing one factor tending to zero locally in
L². Cauchy–Schwarz gives convergence in L¹ on the same box.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B : ℝ}

private theorem abs_bound {f : X → ℝ} (hf : SquareBound μ f A) :
    SquareBound μ (fun x => |f x|) A :=
  .of_le (by simpa only [Real.norm_eq_abs] using hf.meas.norm) hf.int (.of_forall fun _ => (sq_abs _).le) hf.le

private theorem small_product {f g : ℕ → X → ℝ}
    (hf : ∀ n, SquareBound μ (f n) A) (hg : ∀ n, SquareBound μ (g n) B)
    (h : Tendsto (fun n => ∫ x, g n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |f n x * g n x| ∂μ) atTop (𝓝 0) := by
  have hA : 0 < A + 1 := by linarith [(hf 0).nonneg]
  have hs := (h.const_mul (A+1)).sqrt
  rw [mul_zero, Real.sqrt_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_)
  simp_rw [abs_mul]
  exact Real.le_sqrt_of_sq_le (cauchy hA (abs_bound ((hf n).widen (by linarith)))
    (abs_bound (.of_int (hg n).meas (hg n).int)))

variable {U R : ℝ} {u : ℕ → Field} {v : Field} {e : ℕ → ℝ} {p : ℕ → Scalar}

/-- Products of two components converge locally in L¹. -/
theorem VelocityData.product (h : VelocityData U u v)
    (ha : Acoustic e p u) (hg : GradientControl U u) (hR : 0 < R) (i j : Fin 3) :
    (∀ n, Integrable (fun z => fieldComponent (u n) i z * fieldComponent (u n) j z -
      fieldComponent v i z * fieldComponent v j z) (box U R)) ∧
    Tendsto (fun n => ∫ z, |fieldComponent (u n) i z * fieldComponent (u n) j z -
      fieldComponent v i z * fieldComponent v j z| ∂box U R) atTop (𝓝 0) := by
  obtain ⟨_,_,hu⟩ := h.bounded
  obtain ⟨_,hv⟩ := h.limit j
  obtain ⟨_,_,hi⟩ := h.difference i
  obtain ⟨_,_,hj⟩ := h.difference j
  have hμ : box U R ≤ volume := by rw [box_eq]; exact Measure.restrict_le_self
  let f (n : ℕ) (z : ST) := trim U (u n) i z * discrepancy U (u n) v j z
  let g (n : ℕ) (z : ST) := trim U v j z * discrepancy U (u n) v i z
  have he (n) : (f n + g n) =ᵐ[box U R] fun z =>
      fieldComponent (u n) i z * fieldComponent (u n) j z -
        fieldComponent v i z * fieldComponent v j z := by
    rw [box_eq]
    filter_upwards [ae_restrict_mem (region_compact U R).measurableSet] with z hz
    have ht := (mem_region.mp hz).1
    simp only [Pi.add_apply, f, g, discrepancy, trim_eq _ _ ht, fieldComponent]
    ring
  have hf (n) : Integrable (f n) (box U R) := ((hu n i).mul (hj n)).mono_measure hμ
  have hk (n) : Integrable (g n) (box U R) := (hv.mul (hi n)).mono_measure hμ
  have h₁ : Tendsto (fun n => ∫ z, |f n z| ∂box U R) atTop (𝓝 0) :=
    small_product (fun n => reduce (hu n i) hμ) (fun n => reduce (hj n) hμ)
      (h.compact ha hg hR j)
  have h₂ : Tendsto (fun n => ∫ z, |g n z| ∂box U R) atTop (𝓝 0) :=
    small_product (fun _ => reduce hv hμ) (fun n => reduce (hi n) hμ)
      (h.compact ha hg hR i)
  have hs := h₁.add h₂
  rw [add_zero] at hs
  refine ⟨fun n => ((hf n).add (hk n)).congr (he n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_)⟩
  rw [← integral_add (hf n).abs (hk n).abs]
  refine integral_mono_ae (((hf n).add (hk n)).congr (he n)).abs
    ((hf n).abs.add (hk n).abs) ?_
  filter_upwards [he n] with z hz
  rw [← hz]
  exact abs_add_le _ _

end BoltzmannBlowup.Fluid.LerayAveraging
