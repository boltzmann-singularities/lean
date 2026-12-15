module

public import BoltzmannBlowup.Fluid.WeakNS.Spatial
public import BoltzmannBlowup.Fluid.WeakNS.TimeLaw

/-!
# Orthogonality of the integrated discrepancy

Once the pressure gauge of `eq:NS` is reconstructed, the time law on
separated tests identifies all the solenoidal pairings of the velocity
increment. Testing with compact curls proves that the discrepancy is
curl free.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.WeakNS

open Pressure

variable {S ν t : ℝ} {u : Field} {W v : Vector} {φ : Vel → ℝ}

private theorem discrepancy_test (hv : Velocity S u) (ht : t ∈ Icc 0 S)
    (hφ : Test φ) (ν : ℝ) (i : Idx) :
    pair (discrepancy ν u i t) φ =
      pair (component u i t) φ - pair (component u i 0) φ -
        ∫ s in Icc 0 t, pair (rate ν u i s) φ := by
  have hq := hv.rate_reg ν i
  have hc := ((hv.reg i).smooth t ht).continuous
  have hc' := ((hv.reg i).smooth 0 ⟨le_rfl,ht.1.trans ht.2⟩).continuous
  rw [discrepancy,hφ.sub (u := component u i t - component u i 0)
    (hc.sub hc') (primitive_diff hq ht).continuous,hφ.sub hc hc',hφ.pair_primitive hq ht]

/-- The residual after integration from time zero is orthogonal to every
smooth compact solenoidal spatial field. -/
theorem Laws.discrepancy_pair (h : Laws ν S u) (hS : 0 < S) (hv : Velocity S u)
    (ht : t ∈ Icc 0 S) (hw : ∀ i, Test (W i)) (hd : Solenoidal W) :
    pairing (fun i => discrepancy ν u i t) W = 0 := by
  let r := fun s => pairing (fun i => rate ν u i s) W
  have hc : ContinuousOn (fun s => pairing (value u s) W) (Icc 0 S) :=
    continuousOn_finsetSum _ fun i _ => (hw i).cont (hv.reg i)
  have hr : ContinuousOn r (Icc 0 S) :=
    continuousOn_finsetSum _ fun i _ => (hw i).cont (hv.rate_reg ν i)
  have he : pairing (value u t) W - pairing (value u 0) W = ∫ s in Icc 0 t, r s := by
    refine time_law hS hc hr (fun φ hφ => ?_) ht
    refine Eq.trans (setIntegral_congr_fun measurableSet_Icc ?_) (h.momentum_test hw hd hφ)
    intro s hs
    simp only [show r s = _ from rate_pairing hv hs ν hw hd]
  unfold r pairing value at he
  rw [integral_finsetSum _ (fun i _ => (((hw i).cont (hv.rate_reg ν i)).mono
    (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc)] at he
  simp only [pairing,discrepancy_test hv ht (hw _),Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr he

private def slot (i : Idx) (φ : Vel → ℝ) : Vector := fun k => if k = i then φ else 0

private theorem slot_test (hφ : Test φ) (i k : Idx) : Test (slot i φ k) := by
  unfold slot
  split
  · exact hφ
  exact ⟨contDiff_const,HasCompactSupport.zero⟩

private theorem div_slot (i : Idx) (φ : Vel → ℝ) : (∑ k, D k (slot i φ k)) = D i φ := by
  have he (k) : D k (slot i φ k) = if k = i then D i φ else 0 := by
    by_cases h : k = i
    · simp [slot,h]
    funext x
    simp [slot,h,D,Regular.xDeriv]
  simp [he]

private theorem pair_slot (v : Vector) (i : Idx) (φ : Vel → ℝ) :
    pairing v (slot i φ) = pair (v i) φ := by
  have he (k) : pair (v k) (slot i φ k) = if k = i then pair (v i) φ else 0 := by
    by_cases h : k = i <;> simp [slot,h,pair]
  simp [pairing,he]

private theorem curl_probe (h : ∀ W : Vector, (∀ i, Test (W i)) → Solenoidal W → pairing v W = 0)
    (hc : ∀ i, Continuous (v i)) (hφ : Test φ) (i j : Idx) :
    pair (v i) (D j φ) = pair (v j) (D i φ) := by
  let A := slot i (D j φ)
  let B := slot j (D i φ)
  have ha (k) : Test (A k) := slot_test (hφ.coord j) i k
  have hb (k) : Test (B k) := slot_test (hφ.coord i) j k
  have hw (k) : Test ((A - B) k) :=
    ⟨(ha k).smooth.sub (hb k).smooth,(ha k).compact.sub (hb k).compact⟩
  have hd : Solenoidal (A - B) := by
    have he (k) : D k ((A - B) k) = D k (A k) - D k (B k) :=
      D_sub ((ha k).smooth.differentiable (by simp)) ((hb k).smooth.differentiable (by simp)) k
    unfold Solenoidal
    simp only [he,Finset.sum_sub_distrib]
    unfold A B
    rw [div_slot,div_slot,D_comm hφ.smooth i j,sub_self]
  have hp : pairing v (A - B) = pairing v A - pairing v B := by
    rw [pairing,pairing,pairing,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pair,Pi.sub_apply,mul_sub]
    exact integral_sub ((ha k).integrable (hc k)) ((hb k).integrable (hc k))
  have he := h _ hw hd
  rw [hp,sub_eq_zero] at he
  exact (pair_slot v i _).symm.trans (he.trans (pair_slot v j _))

/-- Testing compact curls and using spatial regularity gives pointwise
commutation of the mixed components of the discrepancy. -/
theorem Laws.discrepancy_curl (h : Laws ν S u) (hS : 0 < S) (hv : Velocity S u)
    (ht : t ∈ Icc 0 S) (i j : Idx) :
    D j (discrepancy ν u i t) = D i (discrepancy ν u j t) := by
  have hc (i j : Idx) := (hv.discrepancy_diff_D ht ν i j).continuous
  apply pair_ext (hc i j) (hc j i)
  intro φ hφ
  have he := curl_probe (fun _ => h.discrepancy_pair hS hv ht)
    (fun k => (hv.discrepancy_diff ht ν k).continuous) hφ i j
  rw [hφ.ibp (hv.discrepancy_diff ht ν i) j (hc i j),
    hφ.ibp (hv.discrepancy_diff ht ν j) i (hc j i)] at he
  exact neg_injective he

end BoltzmannBlowup.Fluid.WeakNS
