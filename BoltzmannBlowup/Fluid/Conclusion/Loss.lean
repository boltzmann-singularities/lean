module

public import BoltzmannBlowup.Fluid.Conclusion.Curvature
public import BoltzmannBlowup.Fluid.Conclusion.Zero

/-!
# How loss transfers a density gap to the zero-velocity gas

The gain and the zero-velocity slice are both uniformly Lipschitz.
In the loss term of `eq:BE` we freeze the value of the gas at the
origin but keep the full spatial variation of the density. Its leading
term dominates the two Lipschitz errors in `eq:diff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Mild Perturb

variable {ε T U B A t h D c L K : ℝ} {F : Gas}

private theorem loss_freeze (hf : ∀ x y, |F t x 0 - F t y 0| ≤ K * ‖y-x‖ ∧
    |gainZero F t x - gainZero F t y| ≤ K * ‖y-x‖)
    (hr : ∀ x, |rho F t x| ≤ L) (x : Vel) :
    gainZero F t 0 - F t 0 0 * rho F t x - K * (1+L) * ‖x‖ ≤
    gainZero F t x - F t x 0 * rho F t x := by
  obtain ⟨ha,hb⟩ := hf 0 x
  rw [sub_zero] at ha hb
  have hu := mul_le_mul ha (hr x) (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [← abs_mul] at hu
  linarith only [(abs_le.mp hb).2,(abs_le.mp hu).1]

/-- At zero velocity, a density gap large enough to dominate the gain increment
forces the second difference to have a positive time derivative. -/
theorem loss_sample (he : Solution ε T U B F) (hU : T ≤ U) (ht : t ∈ Ioo 0 T)
    (hh : 0 < h) (hD : 0 < D) (hc : 0 < c) (hl : c ≤ F t 0 0)
    (hf : ∀ x y, |F t x 0 - F t y 0| ≤ K * ‖y-x‖ ∧
      |gainZero F t x - gainZero F t y| ≤ K * ‖y-x‖)
    (hr : ∀ x, |rho F t x| ≤ L) (hd : D ≤ Pulse.diff h (rho F t))
    (hsmall : 2*K*(1+L)*h ≤ (c/2)*D) :
    ∃ z : ℝ, ((ε^2)⁻¹ * (c/2)) * D ≤ z ∧ HasDerivAt (secondSample F h) z t := by
  let p (x : Vel) := gainZero F t x - F t x 0 * rho F t x
  let y := h • axis 0
  have hy : ‖y‖ = h := by
    rw [show y = h • axis 0 from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    simp [axis,EuclideanSpace.single,PiLp.norm_single]
  refine ⟨(ε^2)⁻¹ * p y + (ε^2)⁻¹ * p (-y) - 2 * ((ε^2)⁻¹ * p 0),?_,?_⟩
  · have h₁ := loss_freeze hf hr y
    have h₂ := loss_freeze hf hr (-y)
    rw [hy] at h₁
    rw [norm_neg,hy] at h₂
    have h₃ := mul_le_mul hl hd hD.le (hc.le.trans hl)
    unfold Pulse.diff at h₃
    rw [mul_assoc,← mul_add, mul_left_comm 2,← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold p
    dsimp [y] at *
    linarith only [h₁,h₂,h₃,hsmall]
  · unfold secondSample axisSlice
    simp only [neg_smul,zero_smul]
    have hd := zero_velocity_equation he hU ht
    exact ((hd y).add (hd (-y))).sub ((hd 0).const_mul 2)

/-- A time weight in the error comparison also controls the unweighted cost. -/
theorem small_step {r τ d : ℕ → ℝ} (hp : ∀ n, 0 < r n ∧ 0 < τ n ∧ 0 < d n)
    (hτ : Tendsto τ atTop (𝓝 0)) (hh : Tendsto
      (fun n => r n * τ n ^ (-(1:ℝ)/16) / d n) atTop (𝓝 0)) :
    Tendsto (fun n => r n / d n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun n => div_nonneg (hp n).1.le (hp n).2.2.le) ?_
  filter_upwards [hτ.eventually_lt_const zero_lt_one] with n hn
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (hp n).1.le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hp n).2.1 hn.le (by norm_num))) (hp n).2.2.le

/-- Density gaps and positive lower bounds force second and third
spatial derivatives to become unbounded at the focus. -/
theorem spatial_breakdown {δ : ℝ} {G H : Gas}
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hc : 0 < c)
    (he : Perturbation ε T U B c δ true G H F)
    (hr : ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ L)
    (hb : SpatialBound ε T U B A F)
    (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (Function.uncurry (F t)))
    (hd : Pulse.DensityGap T F) :
    AxisUnbounded 2 T F ∧ AxisUnbounded 3 T F ∧ SecondDerivativeRate T F := by
  obtain ⟨r,τ,d,hp,h₁,h₂,h₃,h₄,hscale,hmargin,hg⟩ := hd
  obtain ⟨R,hR,hf⟩ := gainZero_increment hb
  have h₅ := (small_step hp h₂ h₄).const_mul (2*R*(1+L))
  rw [mul_zero] at h₅
  have hM := mul_pos hc (M_pos 0)
  have hu (t) (ht : t ∈ Ioo 0 T) : t ∈ Icc 0 U := ⟨ht.1.le,ht.2.le.trans hU⟩
  have ha (t) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (axisSlice F t) :=
    (hs t ⟨ht.1.le,ht.2⟩).comp (f := fun r : ℝ => (r • axis 0,(0:Vel))) (by fun_prop)
  have hc' := mul_pos (by positivity : 0 < (ε^2)⁻¹) (half_pos hM)
  have hw : ∀ᶠ n in atTop, ∀ s, T-s ∈ Icc (τ n/2) (τ n) →
      ∃ z : ℝ, ((ε^2)⁻¹ * (c*M 0/2)) * d n ≤ z ∧ HasDerivAt (secondSample F (r n)) z s := by
    filter_upwards [hg,h₂.eventually_lt_const hT,h₅.eventually_lt_const (half_pos hM)]
      with n hn ht₀ hstep
    intro s hh
    obtain ⟨pr,pτ,pd⟩ := hp n
    have ht : s ∈ Ioo 0 T :=
      ⟨by linarith only [ht₀,hh.2],by linarith only [pτ,hh.1]⟩
    refine loss_sample (L := L) he.toSolution hU ht pr pd hM
      (by simpa only [thermalTail_zero] using he.lower s (hu s ht) 0 0)
      (hf s (hu s ht)) ?_ (hn s hh) ?_
    · intro x
      rw [abs_of_nonneg (show 0 ≤ rho F s x from integral_nonneg
        fun v => (he.positive _ (hu s ht) x v).le)]
      exact hr s ⟨ht.1.le,ht.2⟩ x
    · change 2*R*(1+L) * (r n / d n) < c*M 0/2 at hstep
      rw [← mul_div_assoc,div_lt_iff₀ pd] at hstep
      exact hstep.le
  have h₂' := second_of_windows hT ha hc' hp h₁ h₂ h₃ hw
  exact ⟨h₂',h₂'.third ha (B := B * 2) (fun t ht y =>
    (he.bound _ (hu _ ht) (y • axis 0) 0).trans
      (mul_le_mul_of_nonneg_left (Gain.envelope_le_two _ _ _ _ _) hb.pos.le)),
    rate_of_windows hT ha hc' hp h₂ hscale hmargin hw⟩

end BoltzmannBlowup.Fluid
