module

public import BoltzmannBlowup.Fluid.Energy.Spatial
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Restriction and integrability of the comparison profiles

The comparison in `sec:regular` must apply on any interval of existence
of the regular solution. `Approximation.mono` restricts the comparison
profile and `Regular.Fluctuation.controlled` derives the required finite
energies from phase decay.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

namespace Energy

open Regular

/-- Restrict the estimates and regularity to an earlier endpoint. -/
theorem Controlled.mono {T S B : ℝ} {f : Gas} (hf : Controlled T f B)
    (h : S ≤ T) : Controlled S f B where
  smooth t ht := hf.smooth t (Icc_subset_Icc le_rfl h ht)
  xcont l hl := (hf.xcont l hl).mono (Set.prod_mono (Icc_subset_Icc le_rfl h) Subset.rfl)
  bound l hl := by
    obtain ⟨K, hK, hB⟩ := hf.bound l hl
    exact ⟨K, hK, fun t ht => hB t (Icc_subset_Icc le_rfl h ht)⟩
  slice l hl t ht := hf.slice l hl t (Icc_subset_Icc le_rfl h ht)
  phase l hl t ht := hf.phase l hl t (Icc_subset_Icc le_rfl h ht)

/-- Allow a larger bound on each derivative of the profile. -/
theorem Controlled.widen {S B B' : ℝ} {f : Gas} (hf : Controlled S f B)
    (h : B ≤ B') : Controlled S f B' where
  smooth := hf.smooth
  xcont := hf.xcont
  bound := hf.bound
  slice := hf.slice
  phase l hl t ht := ⟨(hf.phase l hl t ht).1, (hf.phase l hl t ht).2.trans h⟩

/-- Restrict a comparison profile to the interval of existence of a solution. -/
theorem Approximation.mono {ε T S U V W : ℝ} {A : Gas} (hA : Approximation ε T U V W A)
    (h : S ≤ T) : Approximation ε S U V W A := by
  obtain ⟨ha, f₁, f₂, f₃, r, h₁, h₂, h₃, hr, hf⟩ := hA
  refine ⟨ha.mono h, f₁, f₂, f₃, r, h₁.mono h, h₂.mono h, h₃.mono h, hr.mono h, ?_⟩
  intro t ht y v
  exact (hf t (Icc_subset_Icc le_rfl h ht) y v).mono (Icc_subset_Icc le_rfl h)

end Energy

open Energy Regular

private theorem decay_square {r c b : ℝ} (hr : 0 ≤ r)
    (h : (1 + r) ^ 4 * |b| ≤ c) :
    b ^ 2 ≤ c ^ 2 * (1 + r) ^ (-8 : ℝ) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, le_mul_inv_iff₀ (by positivity),
    mul_comm, show (8 : ℕ) = 4 * 2 by decide, pow_mul]
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow, sq_abs] at h'

/-- Rapid phase decay suffices for all the integrability requirements in
the comparison argument. -/
theorem Regular.Fluctuation.controlled {ε S : ℝ} {g : Gas} (hg : Fluctuation ε S g) :
    ∃ B, Controlled S g B := by
  choose K _ hK using fun l => hg.decay l 4
  let P := fun l (z : Phase) => K l ^ 2 * (1 + ‖z‖) ^ (-8 : ℝ)
  have hi (l) : Integrable (P l) :=
    (integrable_one_add_norm (E := Phase) (μ := volume.prod volume) (r := 8)
      (by norm_num [Phase, Vel, Module.finrank_prod])).const_mul _
  have hle (l) (t) (ht : t ∈ Icc 0 S) (z : Phase) :
      jetSquare l (g t) z ≤ P l z :=
    decay_square (norm_nonneg z) (hK l t ht z)
  have hc (l) (t) (ht : t ∈ Icc 0 S) : Continuous (jetSquare l (g t)) :=
    ((hg.xcont l).comp_continuous (f := fun z : Phase => (t, z))
      (by fun_prop) (fun _ => ⟨ht, mem_univ _⟩)).pow 2
  refine ⟨∑ l ∈ words 6, ∫ z, P l z, ?_⟩
  constructor
  · intro t ht v
    exact (hg.smooth t ht).comp (contDiff_id.prodMk (contDiff_const (c := v)))
  · exact fun l _ => hg.xcont l
  · intro l _
    obtain ⟨C, hC, h⟩ := hg.decay l 0
    exact ⟨C, hC, fun t ht x v => by simpa using h t ht (x, v)⟩
  · intro l _ t ht x
    have H : Integrable (fun v : Vel => K l ^ 2 * (1 + ‖v‖) ^ (-8 : ℝ)) :=
      (integrable_one_add_norm (E := Vel) (r := 8) (by norm_num [Vel])).const_mul _
    refine H.mono' (((hc l t ht).comp
      (show Continuous (fun v : Vel => (x, v)) by fun_prop)).aestronglyMeasurable) ?_
    refine ae_of_all _ fun v => ?_
    rw [Real.norm_eq_abs, abs_sq]
    exact (hle l t ht (x, v)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add_right (by rw [Prod.norm_def]; exact le_max_right _ _) 1)
        (by norm_num)) (sq_nonneg _))
  · intro l hl t ht
    have hs : Integrable (jetSquare l (g t)) := by
      refine (hi l).mono' (hc l t ht).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (show 0 ≤ jetSquare l (g t) z from sq_nonneg _)]
      exact hle l t ht z
    refine ⟨hs, (integral_mono hs (hi l) (hle l t ht)).trans ?_⟩
    exact Finset.single_le_sum (f := fun l => ∫ z, P l z)
      (fun _ _ => integral_nonneg fun _ => by unfold P; positivity) (mem_words.mpr hl)

end BoltzmannBlowup.Fluid
