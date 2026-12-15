module

public import BoltzmannBlowup.Fluid.HeatPositive.Row

/-!
# Comparison with a strict lower barrier

For the temperature equation in §2 (`sec:regular`, `eq:approx`),
the difference of the solution and a proposed lower bound is
nonnegative at spatial infinity and at time zero. At any negative
minimum the lower bound must locally be a strict subsolution.
This local formulation allows a moving compact support.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Positive

open Regular

variable {S t : ℝ} {U : Field} {θ b : ℝ → Vel → ℝ} {x : Vel}

/-- Pointwise strict subsolution, with coordinate lines used for
the derivatives in space. -/
def Strict (S : ℝ) (U : Field) (b : ℝ → Vel → ℝ) (t : ℝ) (x : Vel) : Prop :=
  ∃ (a : ℝ) (p q : Fin 3 → ℝ),
    HasDerivWithinAt (fun s => b s x) a (Icc 0 S) t ∧
    (∀ i, Row (fun s => b t (ray x i s)) (p i) (q i)) ∧
    a + (∑ i, U t x i * p i) < 3 * ∑ i, q i

/-- The temperature cannot touch a strict subsolution from above
at a positive time. The touching value can be arbitrary. -/
theorem no_min (h : Heat S U θ) (ht : t ∈ Ioc 0 S)
    (hb : Strict S U b t x)
    (hm : IsLocalMinOn (fun s => θ s x - b s x) (Icc 0 S) t)
    (hn : ∀ i, IsLocalMin (fun s => θ t (ray x i s) - b t (ray x i s)) 0) : False := by
  obtain ⟨a,p,q,ha,hp,hq⟩ := hb
  have ht' : t ∈ Icc 0 S := ⟨ht.1.le,ht.2⟩
  have ha' : HasDerivWithinAt (fun s => θ s x) (hydroTime S θ t x) (Icc 0 S) t :=
    h.deriv [] t ht' x
  have h₁ := sub_nonpos.mp (time_nonpos ht hm (ha'.sub ha))
  have h₂ (i) := ((ray_smooth (h.smooth t ht') x i).sub (hp i)).sign (hn i)
  have h₃ : (∑ i, U t x i * xDeriv [i] (θ t) x) = ∑ i, U t x i * p i :=
    Finset.sum_congr rfl fun i _ => congrArg _ (sub_eq_zero.mp (h₂ i).1)
  have h₄ : (∑ i, q i) ≤ ∑ i, xDeriv [i,i] (θ t) x :=
    Finset.sum_le_sum fun i _ => sub_nonneg.mp (h₂ i).2
  linarith only [h₁,h₃,h₄,hq,h.equation t ht' x]

/-- A barrier may be replaced near any contact point by a smooth
strict subsolution. -/
def Below (S : ℝ) (U : Field) (b : ℝ → Vel → ℝ) (t : ℝ) (x : Vel) : Prop :=
  ∃ c : ℝ → Vel → ℝ, Function.uncurry b =ᶠ[𝓝 (t,x)] Function.uncurry c ∧ Strict S U c t x

/-- No global minimum at positive time under a local barrier hypothesis. -/
theorem no_global_min (h : Heat S U θ) (ht : t ∈ Ioc 0 S)
    (hb : Below S U b t x)
    (hm : ∀ s ∈ Icc 0 S, ∀ y, θ t x - b t x ≤ θ s y - b s y) : False := by
  obtain ⟨c,he,hc⟩ := hb
  have e₀ : b t x = c t x := he.eq_of_nhds
  refine no_min h ht hc ?_ ?_
  · have htend : Tendsto (fun s => (s,x)) (𝓝[Icc 0 S] t) (𝓝 (t,x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,htend.eventually he] with s hs es
    have e : b s x = c s x := es
    simpa only [e₀,e] using hm s hs x
  · intro i
    have htend : Tendsto (fun s => (t,ray x i s)) (𝓝 0) (𝓝 (t,x)) := by
      have hc' := (ray_deriv x i 0).continuousAt.tendsto
      rw [ray_zero] at hc'
      exact tendsto_const_nhds.prodMk_nhds hc'
    filter_upwards [htend.eventually he] with s es
    have e : b t (ray x i s) = c t (ray x i s) := es
    simpa only [ray_zero,e₀,e] using hm t ⟨ht.1.le,ht.2⟩ (ray x i s)

/-- Comparison on all of space. Nonnegativity of the difference outside
a fixed ball ensures attainment of a negative minimum. -/
theorem comparison (h : Heat S U θ) (R : ℝ)
    (hb : Continuous (Function.uncurry b))
    (hi : ∀ x, b 0 x ≤ θ 0 x)
    (hr : ∀ s ∈ Icc 0 S, ∀ y, R ≤ ‖y‖ → b s y ≤ θ s y)
    (hs : ∀ t ∈ Ioc 0 S, ∀ x, θ t x < b t x → Below S U b t x) :
    ∀ t ∈ Icc 0 S, ∀ x, b t x ≤ θ t x := by
  intro t ht x
  by_contra! hn
  let A := Icc 0 S ×ˢ Metric.closedBall (0 : Vel) R
  have hA : IsCompact A := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hx : (t,x) ∈ A := by
    refine ⟨ht,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (lt_of_not_ge fun hy => hn.not_ge (hr t ht x hy)).le
  let f (z : ℝ × Vel) := θ z.1 z.2 - b z.1 z.2
  have hf : ContinuousOn f A := ((h.continuous []).sub hb.continuousOn).mono
    (prod_mono le_rfl (subset_univ _))
  obtain ⟨⟨s,y⟩,hy,hm⟩ := hA.exists_isMinOn ⟨_,hx⟩ hf
  have hn' : θ s y - b s y < 0 := (hm hx).trans_lt (sub_neg.mpr hn)
  have ht' : s ∈ Ioc 0 S := by
    refine ⟨lt_of_le_of_ne hy.1.1 ?_,hy.1.2⟩
    rintro rfl
    exact (sub_nonneg.mpr (hi y)).not_gt hn'
  refine no_global_min h ht' (hs s ht' y (sub_neg.mp hn')) ?_
  intro a ha z
  by_cases he : R ≤ ‖z‖
  · exact hn'.le.trans (sub_nonneg.mpr (hr a ha z he))
  · have hz : (a,z) ∈ A := ⟨ha,by rw [Metric.mem_closedBall,dist_zero_right]; exact le_of_not_ge he⟩
    exact hm hz

end BoltzmannBlowup.Fluid.Thermal.Positive
