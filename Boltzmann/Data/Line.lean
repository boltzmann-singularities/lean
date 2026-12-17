module

public import Boltzmann.Data.Weak
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integration by parts on each characteristic

For §5, `eq:boltz` (1.1), the mild identity identifies the solution on each free
line with an absolutely continuous primitive of the collision source. Its
derivative need only agree with the source almost everywhere. The argument below
therefore accommodates a singularity at time one.

The main declarations are `CharacteristicIdentity`, `integral_primitive_mul_deriv`
and `distributional_line`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set
open scoped ContDiff

/-- The mild equation along every free characteristic on the closed slab. -/
def CharacteristicIdentity (f Q : Gas) : Prop :=
  ∀ y v : Vel, ∀ t ∈ Icc (0 : ℝ) 2,
    f t (y + t • v) v = f 0 y v + ∫ a in (0 : ℝ)..t, Q a (y + a • v) v

/-- Differentiating a test function along free flight gives the transport operator. -/
theorem hasDerivAt_test_line {φ : ℝ × Vel × Vel → ℝ} (hc : ContDiff ℝ ∞ φ)
    (y v : Vel) (t : ℝ) :
    HasDerivAt (fun a => φ (a, y + a • v, v)) (transportTest φ (t, y + t • v, v)) t := by
  have hv : HasDerivAt (fun a : ℝ => y + a • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
  have hp := (hasDerivAt_id' t).prodMk (hv.prodMk (hasDerivAt_const t v))
  exact ((hc.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hp

/-- A time derivative can be moved from an absolutely continuous primitive
to a test function vanishing at both endpoints. -/
theorem integral_primitive_mul_deriv {f q ψ : ℝ → ℝ} {c : ℝ}
    (hi : IntervalIntegrable q volume 0 2)
    (hp : ∀ t ∈ Icc (0 : ℝ) 2, f t = c + ∫ a in (0 : ℝ)..t, q a)
    (hs : ContDiff ℝ 1 ψ) (h0 : ψ 0 = 0) (h2 : ψ 2 = 0) :
    (∫ t in Ioo (0 : ℝ) 2, f t * deriv ψ t) + (∫ t in Ioo (0 : ℝ) 2, q t * ψ t) = 0 := by
  let F := fun t => c + ∫ a in (0 : ℝ)..t, q a
  have hconst : AbsolutelyContinuousOnInterval (fun _ => c) 0 2 :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have hF : AbsolutelyContinuousOnInterval F 0 2 :=
    hconst.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hψ : AbsolutelyContinuousOnInterval ψ 0 2 := hs.contDiffOn.absolutelyContinuousOnInterval
  have hleft : (∫ t in Ioo (0 : ℝ) 2, f t * deriv ψ t) = ∫ t in (0 : ℝ)..2, F t * deriv ψ t := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hp t (Ioo_subset_Icc_self ht)]
  have hright : (∫ t in Ioo (0 : ℝ) 2, q t * ψ t) = ∫ t in (0 : ℝ)..2, deriv F t * ψ t := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 by norm_num)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht hmem
    have hd : HasDerivAt F (q t) t :=
      (ht (uIoc_subset_uIcc hmem) 0 (by simp)).const_add c
    rw [hd.deriv]
  rw [hleft, hright, hF.integral_mul_deriv_eq_deriv_mul hψ, h2, h0]
  ring

/-- The characteristic identity pairs to zero against the transported test
along each free line on which the source is integrable. -/
theorem distributional_line {f Q : Gas} (hid : CharacteristicIdentity f Q)
    {φ : ℝ × Vel × Vel → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ openSlab)
    (y v : Vel) (hi : IntegrableOn (fun t => Q t (y + t • v) v) (Ioo (0 : ℝ) 2)) :
    (∫ t in Ioo (0 : ℝ) 2, f t (y + t • v) v * transportTest φ (t, y + t • v, v)) +
    (∫ t in Ioo (0 : ℝ) 2, Q t (y + t • v) v * φ (t, y + t • v, v)) = 0 := by
  let ψ := fun t : ℝ => φ (t, y + t • v, v)
  have hψ : ContDiff ℝ 1 ψ := (hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    (f := fun t : ℝ => (t, y + t • v, v)) (by fun_prop)
  have hz (t : ℝ) (ht : t ∉ Ioo (0 : ℝ) 2) : ψ t = 0 :=
    image_eq_zero_of_notMem_tsupport (f := φ) (x := (t, y + t • v, v)) (fun h => ht (hs h).1)
  have he (t : ℝ) : deriv ψ t = transportTest φ (t, y + t • v, v) :=
    (hasDerivAt_test_line hc y v t).deriv
  have hq := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (show (0 : ℝ) ≤ 2 by norm_num)).mpr hi
  have h := integral_primitive_mul_deriv (f := fun t => f t (y + t • v) v)
    hq (hid y v) hψ (hz 0 (by simp)) (hz 2 (by simp))
  simp only [he] at h
  exact h

end Boltzmann
