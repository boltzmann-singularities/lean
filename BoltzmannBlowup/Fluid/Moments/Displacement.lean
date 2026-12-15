module

public import BoltzmannBlowup.Fluid.Moments.Spatial

/-!
# The equation for spatial differences

Subtracting the two translated equations gives the integral estimate
used for (5.5), `eq:integrated`. In the term with the local moment
of the full gas, we separate the homogeneous Maxwellian. The mass
of the difference is bounded both by its own moment and by its
uniform smallness in the displacement.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U B c D L J t r X : ℝ} {F : Gas}

/-- Gas evaluated at a translated spatial argument. -/
def shifted (i : Fin 3) (r : ℝ) (F : Gas) : Gas :=
  fun t x v => F t (x + r • axis i) v

/-- Spatial translation preserves joint continuity and the uniform
time majorant of sources. -/
theorem source_shift (h : Mild.Source T U F) (i : Fin 3) (r : ℝ) :
    Mild.Source T U (shifted i r F) := by
  obtain ⟨K,hK⟩ := h.bounded
  refine ⟨?_,K,fun t ht _ v => hK t ht _ v⟩
  exact ContinuousOn.comp h.joint (f := fun p : ℝ × Phase =>
    (p.1,p.2.1 + r • axis i,p.2.2)) (by fun_prop) (fun _ hz => ⟨hz.1,trivial⟩)

/-- A difference of translated sources is again an admissible source. -/
theorem source_increment (h : Mild.Source T U F) (i : Fin 3) (r : ℝ) :
    Mild.Source T U (increment i r F) := (source_shift h i r).sub h

/-- Displace the transport integral. -/
theorem shifted_transport (ε : ℝ) (F : Gas) (i : Fin 3) (r t : ℝ) (x v : Vel) :
    Mild.transportIntegral ε (shifted i r F) t x v =
    Mild.transportIntegral ε F t (x + r • axis i) v := by
  unfold Mild.transportIntegral shifted
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change F s (freeX ε (s - t) x v + r • axis i) v = F s (freeX ε (s-t) (x + r • axis i) v) v
  rw [freeX, freeX, add_right_comm]

namespace Control

/-- The source of the equation for a spatial difference. -/
theorem increment_source (h : Control ε T U B c D F) (i : Fin 3) (r : ℝ) :
    Mild.Source T U (increment i r (Mild.signed ε F)) := by
  obtain ⟨C,hC⟩ := Mild.kernel_bounds h.knudsen h.focus h.slab
  exact source_increment (hC.signed_source h.knudsen h.radius h.toSolution.weighted) i r

/-- Spatial translation commutes with free flight. -/
theorem increment_eq (h : Control ε T U B c D F) (i : Fin 3) (r : ℝ) (ht : t ∈ Icc 0 U) :
    increment i r F t = (fun x v => increment i r F 0 (freeX ε (-t) x v) v) +
      Mild.transportIntegral ε (increment i r (Mild.signed ε F)) t := by
  obtain ⟨C,hC⟩ := Mild.kernel_bounds h.knudsen h.focus h.slab
  have hs := hC.signed_source h.knudsen h.radius h.toSolution.weighted
  have he : increment i r (Mild.signed ε F) =
      shifted i r (Mild.signed ε F) - Mild.signed ε F := rfl
  rw [he, transport_sub (source_shift hs i r) hs ht]
  funext x v
  have hp : freeX ε (-t) x v + r • axis i = freeX ε (-t) (x + r • axis i) v :=
    add_right_comm _ _ _
  simp only [increment, Pi.add_apply, Pi.sub_apply, shifted_transport, hp]
  rw [solution_backward h.toSolution ht, solution_backward h.toSolution ht]
  ring

/-- Coarse global norm at all displacements, used to start the iteration. -/
theorem increment_coarse (h : Control ε T U B c D F) (ht : t ∈ Icc 0 U)
    (i : Fin 3) (r : ℝ) :
    Bound (7/4) (increment i r F t) (D+D) := by
  have hf := (h.phase t ht).lower (show (7:ℝ)/4 ≤ 2 by norm_num)
  have he : increment i r F t =
      (fun x v => (F t - equilibrium) (x + r • axis i) v) - (F t - equilibrium) := by
    funext x v
    simp only [increment, Pi.sub_apply, equilibrium, sub_sub_sub_cancel_right]
  rw [he]
  exact (hf.translate _).sub hf

private theorem displacement_scale {a k m : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ k) (hm : 0 ≤ m)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hr : 0 ≤ r) (hx : 0 ≤ X) :
    2 * ((a*k + a*k + (m+m)) * X + r*L*k*(D+D)) ≤
      (2 * (a+a + (m+m) + L*(D+D))) * k * (X+r) := by
  have hk' := zero_le_one.trans hk
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hm) hx
  linarith only [h₁, mul_nonneg (mul_nonneg ha hk') hr, mul_nonneg (mul_nonneg hm hk') hr,
    mul_nonneg (mul_nonneg (mul_nonneg hL hD) hk') hx]

/-- The absolute source estimate for finite differences, linear in the
current moment and the displacement. -/
theorem increment_bound (h : Control ε T U B c D F) (hTU : T ≤ U)
    (hL : 0 ≤ L) (hm : IncrementMass T L F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i r, 0 < r → ∀ t ∈ Ico 0 T, ∀ X : ℝ,
      Bound (7/4) (increment i r F t) X →
      Bound (7/4) (increment i r (Mild.signed ε F) t)
        (K * timeWeight T t * (X + r)) := by
  obtain ⟨a,ha,hf⟩ := h.mass_bound
  let m := moment 2 M
  have he : VBound (7/4) M m := equilibrium_moment.lower (by norm_num)
  have hD := h.nonneg
  have hn : 0 ≤ m := he.nonneg
  let K := 2 * (a+a + (m+m) + L*(D+D))
  refine ⟨(ε^2)⁻¹ * K, by unfold K; positivity, fun i r hr t ht X hX => ?_⟩
  have ht' : t ∈ Mild.regularTimes T U := ⟨⟨ht.1,ht.2.le.trans hTU⟩, ht.2.ne⟩
  let V := equilibrium + equilibrium
  let R := (fun x v => (F t - equilibrium) (x + r • axis i) v) + (F t - equilibrium)
  have hsplit : shifted i r F t + F t = R + V := by
    funext x v
    simp only [R,V,shifted,Pi.add_apply,Pi.sub_apply,equilibrium]
    ring
  have hphase := (h.phase t ht'.1).lower (show (7:ℝ)/4 ≤ 2 by norm_num)
  have hR : Bound (7/4) R (D+D) := (hphase.translate _).add hphase
  have hft := (h.joint.phase ht'.1).measurable
  have hst : Measurable (Function.uncurry (shifted i r F t)) :=
    hft.comp (show Measurable (fun z : Phase => (z.1 + r • axis i,z.2)) by fun_prop)
  have hd : Bound (7/4) (shifted i r F t - F t) X := hX
  have hq := hd.difference hR hst hft (fun x => hf t ht' (x+r • axis i))
    (hf t ht') (hm i r hr t ht) (V := V) (fun _ => he.add he) hsplit (by norm_num) (by norm_num)
  have hi : increment i r (Mild.signed ε F) t = fun x v => (ε^2)⁻¹ *
      (collision (shifted i r F t) (shifted i r F t) - collision (F t) (F t)) x v := by
    funext x v
    simp only [increment,Mild.signed,collision,Pi.sub_apply,mul_sub]
    rfl
  rw [hi]
  refine (hq.scale _).widen ?_
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε)), mul_assoc ((ε^2)⁻¹ * K), mul_assoc ((ε^2)⁻¹),
    ← mul_assoc K]
  exact mul_le_mul_of_nonneg_left
    (displacement_scale ha (Gain.timeWeight_one ht.2.ne) hn hL hD hr.le hX.nonneg) (by positivity)

end Control

end BoltzmannBlowup.Fluid.Moments
