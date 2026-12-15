module

public import BoltzmannBlowup.Fluid.CostBound.Comparison
public import BoltzmannBlowup.Fluid.CostBound.Cutoff

/-!
# A finite comparison on slices of bounded entropy

Remark 4 after `sec:conclude`. The common velocity cutoff is included
as a mass test and multiplied into all gain tests. The resulting
comparisons involve only the bounded rational renormalisation of
the two slices.
The main declarations are `crop_tests` and `low_entropy`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Global.CostBound

open Renormalized GainCompact

variable {B δ H η : ℝ} {f g : Vel → ℝ}

/-- The discrepancy of a renormalised velocity average. -/
def gap (B : ℝ) (f g ψ : Vel → ℝ) :=
  |(∫ v, ψ v * trunc B (f v)) - ∫ v, ψ v * trunc B (g v)|

/-- Nonnegativity of each discrepancy. -/
theorem gap_nonneg (B : ℝ) (f g ψ : Vel → ℝ) : 0 ≤ gap B f g ψ := abs_nonneg _

/-- Include the cutoff and absorb it into each gain test. -/
theorem crop_tests (χ : ContDiffBump (0 : Vel)) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ (S : Finset (Vel → ℝ)) (σ : ℝ), 0 < σ ∧
      (∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) ∧
      ∀ {f g : Vel → ℝ}, Slice f → Slice g → (∀ ψ ∈ S, gap B f g ψ ≤ σ) →
        (∫ v, |Qplus (crop B χ f) (crop B χ f) v - Qplus (crop B χ g) (crop B χ g) v|) ≤ δ ∧
        |mass (crop B χ f) - mass (crop B χ g)| ≤ δ := by
  classical
  obtain ⟨P,r,hr,hP,ht⟩ := finite_tests_signed hB χ.rOut_pos hδ
  let T (ψ : Vel → ℝ) (v : Vel) := ψ v * χ v
  let S := insert (χ : Vel → ℝ) (P.image T)
  have hχ : (χ : Vel → ℝ) ∈ S := Finset.mem_insert_self _ _
  have hi (ψ : Vel → ℝ) (hψ : ψ ∈ P) : T ψ ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ψ,hψ,rfl⟩)
  refine ⟨S,min δ r,lt_min hδ hr,?_,fun {f g} hf hg hs => ⟨?_,
    (hs _ hχ).trans (min_le_left _ _)⟩⟩
  · intro ψ h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨χ.continuous,χ.hasCompactSupport⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(hP p hp).1.mul χ.continuous,(hP p hp).2.mul_right⟩
  · refine ht _ _ (crop_confined χ hB hf) (crop_confined χ hB hg) (fun ψ hψ => ?_)
    have he (p : Vel → ℝ) (v : Vel) : crop B χ p v * ψ v = T ψ v * trunc B (p v) := by
      unfold crop T
      ring
    simp_rw [he]
    exact (hs _ (hi ψ hψ)).trans (min_le_right _ _)

private theorem mass_low (hf : Slice f) (he : localEntropy f ≤ H) :
    mass f ≤ H + Real.exp 1 := by
  have h := hf.mass_bound zero_lt_one
  simp only [one_mul,inv_one] at h
  exact h.trans (add_le_add he le_rfl)

/-- A uniformly bounded local entropy allows comparison by a fixed
finite list of tests at sufficiently large caps. -/
theorem low_entropy (V : ℝ) (hH : 0 ≤ H) (hη : 0 < η) :
    ∃ B > (0:ℝ), ∃ (S : Finset (Vel → ℝ)) (σ A : ℝ), 0 < σ ∧ 0 < A ∧
      (∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) ∧
      ∀ {a b : ℝ} {f g : Vel → ℝ}, A ≤ a → A ≤ b → Slice f → Slice g →
        localEntropy f ≤ H → localEntropy g ≤ H → (∀ ψ ∈ S, gap B f g ψ ≤ σ) →
        costBall V a b f g ≤ η := by
  let L := H + Real.exp 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos hH (Real.exp_pos _)
  let δ := η / scale V L
  have hc := scale_pos V hL.le
  have hδ : 0 < δ := div_pos hη hc
  obtain ⟨B,hB,χ,ht⟩ := choose_crop hH hL hδ
  obtain ⟨S,σ,hσ,hS,hgaps⟩ := crop_tests χ hB hδ
  refine ⟨B,hB,S,σ,L/δ,hσ,div_pos hL hδ,hS,fun {a b f g} ha hb hf hg ef eg hs => ?_⟩
  have hn := mass_low hf ef
  have hm := mass_low hg eg
  obtain ⟨hq,hr⟩ := hgaps hf hg hs
  exact (compare V hL.le (ht hf hn ef) (ht hg hm eg) hf.nonneg hg.nonneg
    (multiplier_small hL hδ hf.mass_nonneg hn ha)
    (multiplier_small hL hδ hg.mass_nonneg hm hb) hq hr).trans_eq (div_mul_cancel₀ η hc.ne')

end BoltzmannBlowup.Fluid.Global.CostBound
