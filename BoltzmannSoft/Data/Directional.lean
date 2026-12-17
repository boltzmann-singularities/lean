module

public import BoltzmannSoft.Data.Intrinsic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Exact size of spatial derivatives of the initial Gaussian

Remark 2 (`rem:data`, §1.2) states that the spatial
supremum of each pure first-coordinate derivative of order j has size
d B(V) D(V)^j. The same holds in every unit direction. For the lower
bound, take a step of size 2^(j+1)/D(V) from the spatial maximum. The
decay of all displaced values forces the j-th difference to retain at
least half of the central value. The main result is
`Initial.datum_directional_scaling`.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannSoft.Initial

private theorem forward_tail {f : ℝ → ℝ} {h A : ℝ} (hh : 0 ≤ h)
    (hf : ∀ x, h ≤ x → |f x| ≤ A) (n : ℕ) (x : ℝ) (hx : h ≤ x) :
    |forward f h n x| ≤ 2 ^ n * A := by
  induction n generalizing x with
  | zero => simpa only [forward, pow_zero, one_mul] using hf x hx
  | succ n ih =>
    rw [forward, pow_succ]
    apply (abs_sub _ _).trans
    linarith only [ih x hx, ih (x+h) (hx.trans (le_add_of_nonneg_right hh))]

private theorem large_derivative {f : ℝ → ℝ} {j : ℕ} (hf : ContDiff ℝ j f)
    {h A M : ℝ} (hh : 0 < h) (hA : 0 ≤ A) (h₀ : f 0 = A)
    (hsmall : ∀ x, h ≤ x → |f x| ≤ A / 2 ^ (j+1))
    (hM : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) : A / 2 ≤ M * h ^ j := by
  have ht := forward_recovery f h 0 j
  rw [h₀, abs_of_nonneg hA, zero_add] at ht
  have hb := forward_bound hf hM h 0
  rw [Real.norm_of_nonneg hh.le] at hb
  have hs := Finset.sum_le_sum (s := Finset.range j)
    (fun n _ => forward_tail hh.le hsmall n h le_rfl)
  rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)] at hs
  have hu : ((2:ℝ) ^ j - 1) / (2 - 1) * (A / 2 ^ (j+1)) ≤ A / 2 := by
    rw [pow_succ]
    field_simp
    linarith only [hA]
  linarith only [ht, hb, hs, hu]

private theorem gaussian_small {A D : ℝ} (hA : 0 ≤ A) (hD : 0 < D)
    (j : ℕ) {x : ℝ} (hx : 2 ^ (j+1) / D ≤ x) :
    |A * Real.exp (-((1 + D ^ 2) * x ^ 2))| ≤ A / 2 ^ (j+1) := by
  have hx' := (div_le_iff₀ hD).mp hx
  have hc : 1 ≤ (2:ℝ) ^ (j+1) := one_le_pow₀ (by norm_num)
  have ht : (2:ℝ) ^ (j+1) ≤ (1 + D ^ 2) * x ^ 2 + 1 := by
    have hm : x * D ≤ (x * D) ^ 2 := by
      exact le_self_pow₀ (hc.trans hx') (by norm_num)
    nlinarith only [hx',hm,sq_nonneg x]
  rw [abs_of_nonneg (by positivity), Real.exp_neg, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr
    (ht.trans (Real.add_one_le_exp _))) hA

/-- Spatial supremum of the absolute pure directional derivative of the datum. -/
def directionalSup (k : Kernel) (d : ℝ) (j : ℕ) (e v : Vel) : ℝ :=
  ⨆ x : Vel, |iteratedFDeriv ℝ j (fun y => datum k d y v) x (fun _ => e)|

private theorem directional_upper {k : Kernel} {d : ℝ} (hd : 0 < d)
    {j : ℕ} {e : Vel} (he : ‖e‖ = 1) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z : Vel × Vel, ‖iteratedFDeriv ℝ j (fun p : Vel × Vel => datum k d p.1 p.2) z‖ ≤
        C * |d| * profile k z.2 * width k z.2 ^ j *
          Real.exp (-((1 + width k z.2 ^ 2 / 2) * ‖z.1 + z.2‖ ^ 2)))
    (v x : Vel) :
    |iteratedFDeriv ℝ j (fun y => datum k d y v) x (fun _ => e)| ≤
      C * (d * profile k v * width k v ^ j) := by
  have h := (iteratedFDeriv ℝ j (fun y => datum k d y v) x).le_opNorm (fun _ => e)
  simp only [he, Finset.prod_const_one, mul_one, Real.norm_eq_abs] at h
  have hs : ContDiff ℝ j (fun p : Vel × Vel => datum k d p.1 p.2) := (datum_analytic k d).contDiff
  refine (h.trans (spatial_derivative_le_phase hs x v)).trans ((hb (x,v)).trans ?_)
  have hp := profile_pos k v
  have hw := width_pos k v
  rw [abs_of_pos hd, ← mul_assoc, ← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))

private theorem directional_lower (k : Kernel) {d : ℝ} (hd : 0 < d)
    (j : ℕ) {e : Vel} (he : ‖e‖ = 1) (v : Vel)
    (hb : BddAbove (range fun x => |iteratedFDeriv ℝ j (fun y => datum k d y v) x (fun _ => e)|)) :
    (2 * (2 ^ (j+1) : ℝ) ^ j)⁻¹ * (d * profile k v * width k v ^ j) ≤
      directionalSup k d j e v := by
  let F := fun x => datum k d x v
  let G := fun x => F (x + -v)
  let L := ContinuousLinearMap.toSpanSingleton ℝ e
  let f := G ∘ L
  have hP : ContDiff ℝ j (fun z : Vel × Vel => datum k d z.1 z.2) := (datum_analytic k d).contDiff
  have hF : ContDiff ℝ j F := hP.comp (f := fun x => (x,v)) (contDiff_id.prodMk contDiff_const)
  have hG : ContDiff ℝ j G := hF.comp (contDiff_id.add contDiff_const)
  have hf : ContDiff ℝ j f := hG.comp L.contDiff
  have hM (x : ℝ) : ‖iteratedFDeriv ℝ j f x‖ ≤ directionalSup k d j e v := by
    unfold f
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iteratedFDeriv,
      L.iteratedFDeriv_comp_right hG x le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [G, iteratedFDeriv_comp_add_right, L, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, Real.norm_eq_abs]
    exact le_ciSup hb (x • e + -v)
  have hval (x : ℝ) : f x =
      d * profile k v * Real.exp (-((1 + width k v ^ 2) * x ^ 2)) := by
    simp only [f, G, L, F, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, datum,
      add_assoc, neg_add_cancel, add_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
  have hp := mul_pos hd (profile_pos k v)
  have hw := width_pos k v
  have h₀ : f 0 = d * profile k v := by simp [hval]
  have hs (x : ℝ) (hx : 2 ^ (j+1) / width k v ≤ x) :
      |f x| ≤ d * profile k v / 2 ^ (j+1) := by
    rw [hval]
    exact gaussian_small hp.le hw j hx
  have ht := large_derivative hf (by positivity) hp.le h₀ hs hM
  rw [div_pow] at ht
  field_simp at ht ⊢
  linarith only [ht]

/-- Exact size of the j-th pure spatial derivative, uniformly over all
unit directions, amplitudes, velocities and kernels. -/
theorem datum_directional_scaling (j : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (k : Kernel) (d : ℝ), 0 < d →
      ∀ e : Vel, ‖e‖ = 1 → ∀ v : Vel,
        c * (d * profile k v * width k v ^ j) ≤ directionalSup k d j e v ∧
        directionalSup k d j e v ≤ C * (d * profile k v * width k v ^ j) := by
  obtain ⟨C,hC,hb⟩ := InitialChain.datum_chain_uniform j
  refine ⟨(2 * (2 ^ (j+1) : ℝ) ^ j)⁻¹,C+1,by positivity,by positivity,fun k d hd e he v => ?_⟩
  have hu := directional_upper hd he hC (hb k d) v
  have hp := profile_pos k v
  have hw := width_pos k v
  exact ⟨directional_lower k hd j he v ⟨_,forall_mem_range.mpr hu⟩,
    (ciSup_le hu).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity))⟩

end BoltzmannSoft.Initial
