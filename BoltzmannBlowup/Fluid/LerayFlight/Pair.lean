module

public import BoltzmannBlowup.Fluid.LerayFlight.Regularize

/-!
# A collision estimate with a bounded multiplier

For the flight estimate in Remark 4 (`sec:conclude`), factor the
signed collision increment through the difference of square roots.
Its quadratic part is paid for by the production and its linear part
by a combination of production, relative entropy, and the square of
the multiplier.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Metric

variable {a b A q ε L D B E κ R : ℝ}

/-- A positive lower bound on the Maxwellian square root on a velocity ball. -/
theorem sqrtM_lower (hR : 0 ≤ R) :
    ∃ l > (0:ℝ), ∀ v ∈ closedBall (0 : Vel) R, l ≤ sqrtM v := by
  have hc : Continuous sqrtM := by unfold sqrtM M; fun_prop
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall (0 : Vel) R).exists_isMinOn
    (nonempty_closedBall.mpr hR) hc.continuousOn
  exact ⟨_,sqrtM_pos v,fun _ hw => hv hw⟩

private theorem split_signed (hε : 0 < ε) (hL : 0 < L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hl : Real.sqrt a ≤ L)
    (hq : q = (Real.sqrt A - Real.sqrt (a*b)) / ε^2) :
    |(A - a*b) / (ε^2 * (2*L))| ≤
      ε^2 / (2*L) * q^2 + Real.sqrt b * |q| := by
  have he : Real.sqrt A = ε^2 * q + Real.sqrt a * Real.sqrt b := by
    rw [hq,Real.sqrt_mul ha,mul_div_cancel₀ _ (pow_ne_zero _ hε.ne'),sub_add_cancel]
  have hd : A-a*b = ε^2 * ε^2 * q^2 + 2 * ε^2 * Real.sqrt a * Real.sqrt b * q := by
    have hh := congrArg (fun x : ℝ => x^2) he
    rw [Real.sq_sqrt hA,add_sq,mul_pow (Real.sqrt a),Real.sq_sqrt ha,Real.sq_sqrt hb] at hh
    rw [hh]
    ring
  rw [abs_div,abs_of_pos (show 0 < ε^2 * (2*L) by positivity),div_le_iff₀ (by positivity),hd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity),abs_mul,abs_of_nonneg (by positivity)]
  have ht : (ε^2 / (2*L) * q^2 + Real.sqrt b * |q|) * (ε^2 * (2*L)) =
      ε^2 * ε^2 * q^2 + 2 * ε^2 * L * Real.sqrt b * |q| := by
    field_simp
  rw [ht]
  gcongr

private theorem partner_bound (w : Vel) (hε : 0 < ε) (hD : D ∈ Icc 0 (B/ε))
    (q b : ℝ) :
    D * (Real.sqrt b * |q|) ≤ D^2/2 * M w + q^2/2 +
      B * (((Real.sqrt b - sqrtM w) / ε)^2 + q^2) / 2 := by
  have hb := (le_div_iff₀ hε).mp hD.2
  have hB : 0 ≤ B := (mul_nonneg hD.1 hε.le).trans hb
  let r := (Real.sqrt b - sqrtM w) / ε
  have h₁ : D * sqrtM w * |q| ≤ D^2/2 * M w + q^2/2 := by
    have hs := sq_nonneg (D * sqrtM w - |q|)
    rw [sub_sq,mul_pow,sqrtM_sq,sq_abs] at hs
    linarith only [hs]
  have h₂ : D * ε * r * |q| ≤ B * (r^2 + q^2) / 2 := by
    have hs := sq_nonneg (r - |q|)
    rw [sub_sq,sq_abs] at hs
    have hw : r * |q| ≤ (r^2 + q^2)/2 := by linarith only [hs]
    rw [mul_assoc (D * ε),mul_div_assoc B]
    exact mul_le_mul_of_nonneg_left hw (mul_nonneg hD.1 hε.le) |>.trans
      (mul_le_mul_of_nonneg_right hb (by positivity))
  have he : D * (Real.sqrt b * |q|) = D * sqrtM w * |q| + D * ε * r * |q| := by
    have hd : ε * r = Real.sqrt b - sqrtM w := mul_div_cancel₀ _ hε.ne'
    rw [mul_assoc D ε,hd]
    ring
  rw [he]
  exact add_le_add h₁ h₂

/-- Uniform bound for the collision integrand multiplied by a nonnegative
number at most B/ε. The constant only depends on the velocity ball, the
smoothing parameter, the truncation threshold and an upper bound for ε. -/
theorem pair_bound (hR : 0 ≤ R) (hκ : 0 < κ) (hB : 0 < B) (hE : 0 < E) :
    ∃ K > (0:ℝ), ∀ {ε D a b A q : ℝ} {v : Vel}, ∀ w : Vel,
      0 < ε → ε ≤ E → D ∈ Icc 0 (B/ε) → v ∈ closedBall (0 : Vel) R →
      0 ≤ a → 0 ≤ b → 0 ≤ A → q = (Real.sqrt A - Real.sqrt (a*b)) / ε^2 →
      D * |(A-a*b) / (ε^2 * (2 * smoothed κ v a))| ≤
        D^2/2 * M w + K * (q^2 + ((Real.sqrt b - sqrtM w) / ε)^2) := by
  obtain ⟨l,hl,hlv⟩ := sqrtM_lower hR
  let m := Real.sqrt κ * l
  have hm : 0 < m := by unfold m; positivity
  let S := B * E / (2*m)
  have hS : 0 < S := by unfold S; positivity
  refine ⟨S + 1 + B,by positivity,fun {ε D a b A q v} w hε he hD hv ha hb hA hq => ?_⟩
  let L := smoothed κ v a
  have hL : m ≤ L := by
    have hs := mul_le_mul_of_nonneg_left (hlv _ hv) (Real.sqrt_nonneg κ)
    rw [sqrtM,← Real.sqrt_mul hκ.le] at hs
    exact hs.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right ha))
  have hp := hm.trans_le hL
  have hd : D * (ε^2 / (2*L)) ≤ S := by
    have hu := (le_div_iff₀ hε).mp hD.2
    rw [← mul_div_assoc,sq,← mul_assoc]
    unfold S
    have h₀ := hD.1
    gcongr
  have hh : Real.sqrt a ≤ L := Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (mul_nonneg hκ.le (M_pos v).le))
  refine (mul_le_mul_of_nonneg_left (split_signed hε hp ha hb hA hh hq) hD.1).trans ?_
  rw [mul_add,← mul_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_right hd (sq_nonneg q))
    (partner_bound w hε hD q b)).trans ?_
  let r := (Real.sqrt b - sqrtM w) / ε
  have h₁ := mul_nonneg hS.le (sq_nonneg r)
  have h₂ := mul_nonneg hB.le (sq_nonneg r)
  have h₃ := mul_nonneg hB.le (sq_nonneg q)
  linarith only [h₁,h₂,h₃,sq_nonneg r,sq_nonneg q]


end BoltzmannBlowup.Fluid.LerayFlight
