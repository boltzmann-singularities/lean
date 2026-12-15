module

public import BoltzmannBlowup.Fluid.Pressure.Canonical
public import BoltzmannBlowup.Fluid.Pressure.Testing

/-!
# Pressure cancellation and the curl of the integrated discrepancy

We test the difference of the original and reconstructed `eq:NS`
equations against spatial derivatives of a compact test. Commuting
the two derivatives of this test eliminates the pressure entirely.
After integration on the time slab of `sec:regular` the discrepancy is curl free.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

/-- Difference between the actual velocity increment and the integral
of the acceleration in the canonical pressure gauge. -/
def discrepancy (ν : ℝ) (u : Field) (i : Idx) : Scalar :=
  fun t => component u i t - component u i 0 - primitive (rate ν u i) t

variable {S T t ν : ℝ} {u : Field} {φ : Vel → ℝ}

private theorem interior_cont (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T)
    (i : Idx) : ContinuousOn (Function.uncurry (dt (component u i))) (Ioo 0 S ×ˢ univ) :=
  (h.time_cont i).mono (prod_mono (Ioo_subset_Ioo le_rfl hS.2.le) Subset.rfl)

private theorem potential (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T)
    (ht : t ∈ Ioo 0 S) :
    ∃ p : Vel → ℝ, Differentiable ℝ p ∧
      ∀ i, D i p = dt (component u i) t - rate ν u i t := by
  have hu := velocity h hS
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨P, hp⟩ := h.equation
  obtain ⟨hd, he⟩ := hp t ⟨ht.1, ht.2.trans hS.2⟩
  have hc := (hu.pressure_reg.smooth t ht').differentiable (by simp)
  refine ⟨pressure u t - P t, hc.sub hd, fun i => ?_⟩
  rw [D_sub hc hd]
  funext x
  simp only [Pi.sub_apply, D, dt]
  linarith only [hu.momentum ht' ν i x, he x i]

/-- Cancellation of both pressure gradients on curl tests. -/
theorem pressure_cancel (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T)
    (ht : t ∈ Ioo 0 S) (hφ : Test φ) (i j : Idx) :
    pair (dt (component u i) t) (D j φ) - pair (dt (component u j) t) (D i φ) =
      pair (rate ν u i t) (D j φ) - pair (rate ν u j t) (D i φ) := by
  obtain ⟨p, hp, he⟩ := potential h hS ht
  have hc (a : Idx) := Test.dt_cont (interior_cont h hS a) ht
  have hd (a : Idx) :=
    (((velocity h hS).rate_reg ν a).smooth t (Ioo_subset_Icc_self ht)).continuous
  have hg (a : Idx) : Continuous (D a p) := by
    rw [he]
    exact (hc a).sub (hd a)
  have hcurl := hφ.curl hp hg i j
  rw [he i, he j, (hφ.coord j).sub (hc i) (hd i), (hφ.coord i).sub (hc j) (hd j)] at hcurl
  linarith only [hcurl]

private theorem curl_test_deriv (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T)
    (ht : t ∈ Ioo 0 S) (hφ : Test φ) (i j : Idx) :
    HasDerivAt (fun s => pair (component u i s) (D j φ) - pair (component u j s) (D i φ))
      (pair (rate ν u i t) (D j φ) - pair (rate ν u j t) (D i φ)) t := by
  have hd (i j : Idx) := (hφ.coord j).deriv (h.velocity S hS i) (interior_cont h hS i)
    (fun s hs => h.time s ⟨hs.1, hs.2.trans hS.2⟩ i) ht
  rw [← pressure_cancel h hS ht hφ i j]
  exact (hd i j).sub (hd j i)

private theorem discrepancy_test (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T)
    (ht : t ∈ Icc 0 S) (hφ : Test φ) (i : Idx) :
    pair (discrepancy ν u i t) φ =
      pair (component u i t) φ - pair (component u i 0) φ -
        ∫ s in Icc 0 t, pair (rate ν u i s) φ := by
  have hu := h.velocity S hS i
  have hq := (velocity h hS).rate_reg ν i
  have hc := (hu.smooth t ht).continuous
  have hc' := (hu.smooth 0 ⟨le_rfl, hS.1.le⟩).continuous
  rw [discrepancy, hφ.sub (u := component u i t - component u i 0)
    (hc.sub hc') (primitive_diff hq ht).continuous, hφ.sub hc hc', hφ.pair_primitive hq ht]

/-- The integrated discrepancy is curl free in the weak sense,
including at both time endpoints. -/
theorem discrepancy_weak (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T)
    (ht : t ∈ Icc 0 S) (hφ : Test φ) (i j : Idx) :
    pair (discrepancy ν u i t) (D j φ) = pair (discrepancy ν u j t) (D i φ) := by
  have hu := velocity h hS
  have h₁ := (hφ.coord j).cont (hu.rate_reg ν i)
  have h₂ := (hφ.coord i).cont (hu.rate_reg ν j)
  have he := integrated (((hφ.coord j).cont (hu.reg i)).sub ((hφ.coord i).cont (hu.reg j)))
    (h₁.sub h₂) (fun _ hs => curl_test_deriv h hS hs hφ i j) ht
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc le_rfl ht.2
  rw [discrepancy_test h hS ht (hφ.coord j) i, discrepancy_test h hS ht (hφ.coord i) j]
  simp only [Pi.sub_apply] at he
  rw [integral_sub (h₁.mono hsub).integrableOn_Icc (h₂.mono hsub).integrableOn_Icc] at he
  linarith only [he]

/-- The discrepancy is spatially differentiable. -/
theorem Velocity.discrepancy_diff (h : Velocity S u) (ht : t ∈ Icc 0 S) (ν : ℝ) (i : Idx) :
    Differentiable ℝ (discrepancy ν u i t) :=
  ((((h.reg i).smooth t ht).differentiable (by simp)).sub
    (((h.reg i).smooth 0 ⟨le_rfl, ht.1.trans ht.2⟩).differentiable (by simp))).sub
      (primitive_diff (h.rate_reg ν i) ht)

/-- Coordinate derivative of the discrepancy. -/
theorem Velocity.discrepancy_D (h : Velocity S u) (ht : t ∈ Icc 0 S) (ν : ℝ) (i a : Idx) :
    D a (discrepancy ν u i t) =
      D a (component u i t) - D a (component u i 0) - primitive (dx a (rate ν u i)) t := by
  have h₁ := ((h.reg i).smooth t ht).differentiable (by simp)
  have h₂ := ((h.reg i).smooth 0 ⟨le_rfl, ht.1.trans ht.2⟩).differentiable (by simp)
  rw [discrepancy, D_sub (g := component u i t - component u i 0) (h₁.sub h₂)
    (primitive_diff (h.rate_reg ν i) ht), D_sub h₁ h₂]
  rw [dx, ← primitive_jet (h.rate_reg ν i) ht [a]]
  rfl

/-- First partials of the discrepancy are differentiable. -/
theorem Velocity.discrepancy_diff_D (h : Velocity S u) (ht : t ∈ Icc 0 S)
    (ν : ℝ) (i a : Idx) : Differentiable ℝ (D a (discrepancy ν u i t)) := by
  rw [h.discrepancy_D ht]
  exact ((((h.reg i).coord a).smooth t ht).differentiable (by simp)
    |>.sub ((((h.reg i).coord a).smooth 0 ⟨le_rfl, ht.1.trans ht.2⟩).differentiable (by simp)))
    |>.sub (primitive_diff ((h.rate_reg ν i).coord a) ht)

/-- Classical vanishing of the curl by smooth compact testing. -/
theorem discrepancy_curl (h : ClassicalFlow ν T u) (hS : S ∈ Ioo 0 T)
    (ht : t ∈ Icc 0 S) (i j : Idx) :
    D j (discrepancy ν u i t) = D i (discrepancy ν u j t) := by
  have hu := velocity h hS
  have hc (i j : Idx) := (hu.discrepancy_diff_D ht ν i j).continuous
  apply pair_ext (hc i j) (hc j i)
  intro φ hφ
  have he := discrepancy_weak h hS ht hφ i j
  rw [hφ.ibp (hu.discrepancy_diff ht ν i) j (hc i j),
    hφ.ibp (hu.discrepancy_diff ht ν j) i (hc j i)] at he
  exact neg_injective he

end BoltzmannBlowup.Fluid.Pressure
