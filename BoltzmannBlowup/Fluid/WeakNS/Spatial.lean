module

public import BoltzmannBlowup.Fluid.WeakNS.Separation

/-!
# Spatial testing of divergence and the canonical acceleration

Integration by parts places all spatial derivatives onto the tests.
For the momentum equation of `eq:NS`, the gradient of the canonical
pressure pairs to zero against every compact solenoidal test. For the
mass equation, testing recovers the divergence on each time slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.WeakNS

open Pressure

variable {S ν t : ℝ} {u : Field} {f φ : Vel → ℝ} {W : Vector}

private theorem pair_sum_left {F : Vector} (hF : ∀ i, Continuous (F i)) (hφ : Test φ) :
    pair (∑ i, F i) φ = ∑ i, pair (F i) φ := by
  simp only [pair,Finset.sum_apply,Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => hφ.integrable (hF i)

private theorem pair_sum_right (hf : Continuous f) (hw : ∀ i, Test (W i)) :
    pair f (∑ i, W i) = ∑ i, pair f (W i) := by
  simp only [pair,Finset.sum_apply,Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => (hw i).integrable hf

/-- The divergence as a spatial distribution. -/
theorem div_pair (hv : ∀ i, ContDiff ℝ ∞ (value u t i)) (hφ : Test φ) :
    pairing (value u t) (fun i => D i φ) = -pair (∑ i, D i (value u t i)) φ := by
  have hD (i) := (smooth_D (hv i) i).continuous
  rw [pair_sum_left hD hφ,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hφ.ibp ((hv i).differentiable (by simp)) i (hD i)

/-- Recovery of incompressibility on the full closed interval. -/
theorem Laws.velocity (h : Laws ν S u) (hS : 0 < S)
    (hu : ∀ i, SobolevSlab S (component u i)) : Velocity S u := by
  refine ⟨hu,fun t ht => ?_⟩
  have hv (i) := (hu i).smooth t ht
  refine pair_ext (smooth_sum (fun i => smooth_D (hv i) i)).continuous continuous_zero ?_
  intro φ hφ
  have hc : ContinuousOn (fun s => pairing (value u s) (fun i => D i φ)) (Icc 0 S) :=
    continuousOn_finsetSum _ fun i _ => (hφ.coord i).cont (hu i)
  have hh := time_zero hS hc (fun _ hψ => h.div_test hφ hψ) ht
  change pairing (value u t) (fun i => D i φ) = 0 at hh
  rw [div_pair (u := u) (t := t) hv hφ,neg_eq_zero] at hh
  exact hh.trans (by simp [pair])

private theorem pair_D (hf : ContDiff ℝ ∞ f) (hφ : Test φ) (i : Idx) :
    pair (D i f) φ = -pair f (D i φ) := by
  rw [hφ.ibp (hf.differentiable (by simp)) i (smooth_D hf i).continuous,neg_neg]

private theorem pair_lap (hf : ContDiff ℝ ∞ f) (hφ : Test φ) :
    pair (lap f) φ = pair f (lap φ) := by
  unfold lap
  rw [pair_sum_left (fun i => (smooth_D (smooth_D hf i) i).continuous) hφ,
    pair_sum_right hf.continuous (fun i => (hφ.coord i).coord i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_D (smooth_D hf i) hφ, pair_D hf (hφ.coord i),neg_neg]

private theorem pair_flux (hv : Velocity S u) (ht : t ∈ Icc 0 S) (hφ : Test φ) (i : Idx) :
    pair (flux u i t) φ = -(∑ j, pair (value u t i * value u t j) (D j φ)) := by
  have hp (j) : ContDiff ℝ ∞ (value u t i * value u t j) :=
    ((hv.reg i).smooth t ht).mul ((hv.reg j).smooth t ht)
  have he : flux u i t = ∑ j, D j (value u t i * value u t j) := by
    rw [flux,Finset.sum_apply]
    rfl
  rw [he,pair_sum_left (fun j => (smooth_D (hp j) j).continuous) hφ,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => pair_D (hp j) hφ j

private theorem pair_rate (hv : Velocity S u) (ht : t ∈ Icc 0 S) (ν : ℝ)
    (hφ : Test φ) (i : Idx) :
    pair (rate ν u i t) φ =
      (ν * pair (value u t i) (lap φ) +
        ∑ j, pair (value u t i * value u t j) (D j φ)) + pair (pressure u t) (D i φ) := by
  have hl := smooth_lap ((hv.reg i).smooth t ht)
  have hf := ((hv.flux_reg i).smooth t ht).continuous
  have hp := hv.pressure_reg.smooth t ht
  have he : rate ν u i t = ν • lap (value u t i) - flux u i t - D i (pressure u t) := by
    simp only [rate,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply]
    rfl
  have hm : Continuous (ν • lap (value u t i)) := continuous_const.smul hl.continuous
  have hs : pair (ν • lap (value u t i)) φ = ν * pair (lap (value u t i)) φ := by
    simp only [pair,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [he,hφ.sub (hm.sub hf) (smooth_D hp i).continuous,hφ.sub hm hf,hs,
    pair_lap (f := value u t i) ((hv.reg i).smooth t ht) hφ,pair_flux hv ht hφ,pair_D hp hφ,
    sub_neg_eq_add,sub_neg_eq_add]

/-- The classical spatial rate acts on solenoidal tests by the
pressure-free expression in the weak momentum identity. -/
theorem rate_pairing (hv : Velocity S u) (ht : t ∈ Icc 0 S) (ν : ℝ)
    (hw : ∀ i, Test (W i)) (hd : Solenoidal W) :
    pairing (fun i => rate ν u i t) W = action ν (value u t) W := by
  unfold pairing
  simp only [pair_rate hv ht ν (hw _),Finset.sum_add_distrib]
  rw [← pair_sum_right (hv.pressure_reg.smooth t ht).continuous (fun i => (hw i).coord i)]
  unfold Solenoidal at hd
  rw [hd]
  simp [action,Finset.sum_add_distrib,pair]

end BoltzmannBlowup.Fluid.WeakNS
