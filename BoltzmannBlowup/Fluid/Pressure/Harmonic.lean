module

public import BoltzmannBlowup.Fluid.Pressure.Curl

/-!
# Vanishing of the integrated discrepancy

The difference between the actual velocity increment and its prediction
from the pressure formula of `sec:regular` for `eq:NS` is curl free and divergence
free. It is harmonic and square integrable with two square-integrable
spatial derivatives. Integration by parts forces it to vanish.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open BoltzmannBlowup.Fluid.Regular

/-- A differentiable L² function with zero partial derivatives vanishes. -/
theorem constant_zero {w : Vel → ℝ} (hw : Differentiable ℝ w)
    (hm : MemLp w 2 volume) (hz : ∀ i, D i w = 0) : w = 0 := by
  have hd (x : Vel) : fderiv ℝ w x = 0 := by
    have he (i : Idx) : fderiv ℝ w x (axis i) = 0 := congrFun (hz i) x
    apply norm_le_zero_iff.mp
    simpa only [he, norm_zero, Finset.sum_const_zero] using norm_le_sum_axis (fderiv ℝ w x)
  have h : w = fun _ => w 0 :=
    eq_of_fderiv_eq hw (differentiable_const _)
      (fun x => by rw [hd, (hasFDerivAt_const _ _).fderiv]) 0 rfl
  rw [h] at hm ⊢
  have hz' := (memLp_const_iff (by norm_num) (by norm_num)).mp hm
  rw [measure_univ_of_isAddLeftInvariant, lt_self_iff_false, or_false] at hz'
  rw [hz']
  rfl

/-- The L² Liouville argument for spatially harmonic functions with
two classical derivatives in L². -/
theorem harmonic_zero {w : Vel → ℝ} (hw : Differentiable ℝ w) (hm : MemLp w 2 volume)
    (hd : ∀ i, Differentiable ℝ (D i w)) (hm₁ : ∀ i, MemLp (D i w) 2 volume)
    (hm₂ : ∀ i, MemLp (D i (D i w)) 2 volume) (hl : lap w = 0) : w = 0 := by
  have hi (i : Idx) : (∫ x, w x * D i (D i w) x) = -(∫ x, D i w x ^ 2) := by
    simp_rw [sq]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := w) (g := D i w)
      (v := axis i) ((hm₁ i).integrable_mul (hm₁ i)) (hm.integrable_mul (hm₂ i))
      (hm.integrable_mul (hm₁ i)) (fun x _ => hw x) (fun x _ => hd i x)
  have hs : (∑ i, ∫ x, D i w x ^ 2) = 0 := by
    apply neg_eq_zero.mp
    rw [← Finset.sum_neg_distrib]
    simp_rw [← hi]
    have hi' (i : Idx) (_ : i ∈ Finset.univ) : Integrable (fun x => w x * D i (D i w) x) :=
      hm.integrable_mul (hm₂ i)
    rw [← integral_finsetSum _ hi']
    have he (x : Vel) : (∑ i, D i (D i w) x) = 0 := by
      rw [← Finset.sum_apply]
      exact congrFun hl x
    simp_rw [← Finset.mul_sum, he, mul_zero, integral_zero]
  apply constant_zero hw hm
  intro i
  have h₀ : (∫ x, D i w x ^ 2) = 0 := le_antisymm
    ((Finset.single_le_sum (f := fun i => ∫ x, D i w x ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)).trans hs.le)
    (integral_nonneg fun _ => sq_nonneg _)
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (hm₁ i).integrable_sq).mp h₀
  apply ((hd i).continuous.ae_eq_iff_eq volume continuous_zero).mp
  filter_upwards [ha] with x hx
  exact sq_eq_zero_iff.mp hx

variable {S T t ν : ℝ} {u : Field}

/-- Pass spatial derivatives through the integrated discrepancy. -/
theorem Velocity.discrepancy_jet (h : Velocity S u) (ht : t ∈ Icc 0 S)
    (ν : ℝ) (i : Idx) (l : List Idx) :
    xDeriv l (discrepancy ν u i t) =
      xDeriv l (component u i t) - xDeriv l (component u i 0) -
        primitive (jet l (rate ν u i)) t := by
  have hz : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, ht.1.trans ht.2⟩
  let a := component u i t - component u i 0
  have ha : ContDiff ℝ ∞ a := ((h.reg i).smooth t ht).sub ((h.reg i).smooth 0 hz)
  rw [← jet_sub ((h.reg i).smooth t ht) ((h.reg i).smooth 0 hz)]
  induction l with
  | nil => rfl
  | cons b l ih =>
    change D b (xDeriv l (discrepancy ν u i t)) = _
    have hq := (h.rate_reg ν i).spatial l
    rw [ih, D_sub ((smooth_xDeriv ha l).differentiable (by simp)) (primitive_diff hq ht)]
    exact congrArg (D b (xDeriv l a) - ·) (primitive_jet hq ht [b])

/-- The discrepancy has spatial derivatives of every order in L². -/
theorem Velocity.discrepancy_mem (h : Velocity S u) (ht : t ∈ Icc 0 S)
    (ν : ℝ) (i : Idx) (l : List Idx) :
    MemLp (xDeriv l (discrepancy ν u i t)) 2 volume := by
  have hz : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [h.discrepancy_jet ht]
  exact (((h.reg i).mem l t ht).sub ((h.reg i).mem l 0 hz)).sub
    (primitive_mem ((h.rate_reg ν i).spatial l) ht)

/-- Second partial derivatives of the discrepancy commute. -/
theorem Velocity.discrepancy_comm (h : Velocity S u) (ht : t ∈ Icc 0 S) (ν : ℝ) (i j k : Idx) :
    D j (D k (discrepancy ν u i t)) = D k (D j (discrepancy ν u i t)) := by
  have hz : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, ht.1.trans ht.2⟩
  have hm {g : Vel → ℝ} (hg : ContDiff ℝ ∞ g) :
      xDeriv [j,k] g = xDeriv [k,j] g := D_comm hg j k
  change xDeriv [j,k] (discrepancy ν u i t) = xDeriv [k,j] (discrepancy ν u i t)
  rw [h.discrepancy_jet ht, h.discrepancy_jet ht, hm ((h.reg i).smooth t ht),
    hm ((h.reg i).smooth 0 hz)]
  congr 1
  funext x
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  exact congrFun (hm ((h.rate_reg ν i).smooth s ⟨hs.1, hs.2.trans ht.2⟩)) x

/-- Divergence is zero for the discrepancy. -/
theorem Velocity.discrepancy_div (h : Velocity S u) (ht : t ∈ Icc 0 S) (ν : ℝ) :
    ∑ i, D i (discrepancy ν u i t) = 0 := by
  simp_rw [h.discrepancy_D ht ν]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h.div t ht,
    h.div 0 ⟨le_rfl, ht.1.trans ht.2⟩, sub_self, zero_sub, neg_eq_zero]
  funext x
  rw [Finset.sum_apply]
  unfold primitive
  rw [← integral_finsetSum _ fun i _ => time_int ((h.rate_reg ν i).coord i) ht x]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  rw [← Finset.sum_apply]
  exact congrFun (h.rate_div ⟨hs.1, hs.2.trans ht.2⟩ ν) x

/-- The discrepancy is harmonic. -/
theorem discrepancy_harmonic (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T)
    (ht : t ∈ Icc 0 S) (i : Idx) : lap (discrepancy ν u i t) = 0 := by
  have hu := velocity h hS
  have he (j : Idx) : D j (D j (discrepancy ν u i t)) =
      D i (D j (discrepancy ν u j t)) := by
    rw [discrepancy_curl h hS ht i j, hu.discrepancy_comm ht ν j j i]
  unfold lap
  simp_rw [he]
  rw [← D_sum (fun j => hu.discrepancy_diff_D ht ν j j), hu.discrepancy_div ht ν]
  funext x
  simp [D, xDeriv]

/-- The actual velocity has exactly the canonical acceleration as its
time derivative, in integrated form up to both endpoints. -/
theorem velocity_evolves (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T) (i : Idx) :
    Evolves S (component u i) (rate ν u i) := by
  intro t ht
  have hu := velocity h hS
  exact sub_eq_zero.mp (harmonic_zero (hu.discrepancy_diff ht ν i)
    (hu.discrepancy_mem ht ν i []) (hu.discrepancy_diff_D ht ν i)
    (fun j => hu.discrepancy_mem ht ν i [j]) (fun j => hu.discrepancy_mem ht ν i [j,j])
    (discrepancy_harmonic h hS ht i))

end BoltzmannBlowup.Fluid.Pressure
