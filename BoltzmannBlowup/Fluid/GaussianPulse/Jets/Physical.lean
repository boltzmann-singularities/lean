module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Spatial
public import BoltzmannBlowup.Fluid.Pulse.Pullback

/-!
# Physical derivatives of the Gaussian summands

In `eq:pulse` (3.4) undo the two local scales simultaneously with
the physical phase change. The larger linear factor costs the inverse
spatial radius. The proof of `physical_bound` keeps the full angular
weight of exponent 24 and the exact physical prefactor.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- A physical phase variation written in the local coordinates. -/
def physical (ε T : ℝ) (n : ℕ) (t : ℝ) (p : Phase) : Phase →L[ℝ] Phase :=
  size n p • initialPull ε (T-t) n

/-- Physical increments are exactly recovered by the two local scales. -/
theorem vary_physical (ε T : ℝ) (n : ℕ) (t : ℝ) (p q : Phase) :
    vary n (chart ε T n t p.1 p.2) (physical ε T n t (chart ε T n t p.1 p.2) q) =
      chart ε T n t (p+q).1 (p+q).2 := by
  let u := chart ε T n t p.1 p.2
  have hu : initialPull ε (T-t) n q = (sc n 1 • (q.1+((T-t)/ε) • q.2),ε⁻¹ • q.2) := rfl
  have he : step n u * size n u = sc n (-1) := by
    rw [step,mul_assoc,width_mul_size,mul_one,radius]
  change vary n u (physical ε T n t u q) = _
  rw [vary_eq,physical,smul_apply,hu,Prod.smul_fst,Prod.smul_snd,smul_smul,
    width_mul_size,one_smul,smul_smul (step n u),he]
  simp only [u,chart,Y,freeX,Prod.fst_add,Prod.snd_add,div_eq_mul_inv]
  congr 1 <;> module

/-- The linear cost is uniform throughout the physical time interval. -/
theorem physical_le {ε T t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 T) (n : ℕ) (p : Phase) :
    ‖physical ε T n t p‖ ≤ pullSize ε T * sc n 1 * size n p := by
  have hu : pullSize ε (T-t) ≤ pullSize ε T := by
    have hl := div_nonneg (sub_nonneg.mpr ht.2) hε.le
    have hp := div_nonneg (ht.1.trans ht.2) hε.le
    rw [pullSize,pullSize,abs_of_nonneg hl,abs_of_nonneg hp]
    exact add_le_add (add_le_add le_rfl
      (div_le_div_of_nonneg_right (sub_le_self _ ht.1) hε.le)) le_rfl
  rw [physical,norm_smul_of_nonneg (size_pos n p).le (initialPull ε (T-t) n),mul_comm (size n p)]
  exact mul_le_mul_of_nonneg_right ((initialPull_bound ε (T-t) n).trans
    (mul_le_mul_of_nonneg_right hu (sc_nonneg _ _))) (size_pos n p).le

/-- By definition $Y=ry$. -/
theorem radius_chart (ε T : ℝ) (n : ℕ) (t : ℝ) (x v : Vel) :
    radius n • (chart ε T n t x v).1 = Y ε T t x v := by
  simp only [chart,radius,smul_smul,sc_mul,neg_add_cancel,sc_zero,one_smul]

private theorem amplitude {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (radius n / ε)^3 * (speed n ^ 3)⁻¹ = (velocity ε n ^ 3)⁻¹ := by
  have hr := radius_pos n
  have hs := speed_pos n
  rw [velocity_eq]
  field_simp

/-- The phase estimate with the physical scale in place of the velocity
bracket and the original angular weight. -/
theorem physical_bound {ε T d t : ℝ} {n j : ℕ} {S : Packets}
    (hε : 0 < ε) (ht : t ∈ Icc 0 T) (hn : (S.P n).K₀ ≤ speed n) {C : ℝ} (hC : 0 < C)
    (h : ∀ p : Phase, Bound j (profile S d n ∘ vary n p)
      (C * gaussian n p.1 * envelope d n p)) (x v : Vel) :
    ‖iteratedFDeriv ℝ j (Function.uncurry (shell ε T S d n t)) (x,v)‖ ≤
      (C * pullSize ε T^j * Real.exp ((j:ℝ)^2/2)) * sc n ((j:ℝ)-d) *
        (velocity ε n ^ 3)⁻¹ * Real.exp (-‖Y ε T t x v‖^2/2) *
        shape n (chart ε T n t x v).1 (chart ε T n t x v).2 := by
  let p := chart ε T n t x v
  let L := physical ε T n t p
  let F := Function.uncurry (shell ε T S d n t)
  let G := fun a => (profile S d n ∘ vary n p) (L a)
  have hs : ContDiff ℝ ∞ G :=
    ((profile_smooth hn d).comp (vary_smooth n p)).comp L.contDiff
  have he : (fun a => F ((x,v)+a)) = fun a => (radius n / ε)^3 * G a := by
    funext a
    exact congrArg (fun z => (radius n / ε)^3 * profile S d n z)
      (vary_physical ε T n t (x,v) a).symm
  have ha := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) j (x,v) 0
  rw [he,add_zero] at ha
  have hr := radius_pos n
  have hp := pullSize_pos ε T
  have hm := sc_pos n 1
  have hb := Bound.pullback (p := p) (h p) hC.le (envelope_pos _ _ _).le
    (mul_pos hp hm).le L (physical_le hε ht n p)
  change ‖iteratedFDeriv ℝ j F (x,v)‖ ≤ _
  rw [← ha,jet_mul_const hs (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (radius n / ε)^3)).trans_eq ?_
  have hc : sc n ((j:ℝ)-d) = (sc n 1)^j * sc n (-d) := by
    rw [sc_pow,sc_mul,one_mul,sub_eq_add_neg]
  rw [envelope,hc,← amplitude hε,mul_pow]
  unfold p
  rw [radius_chart]
  ring

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
