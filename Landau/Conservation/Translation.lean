module

public import Landau.Conservation.Pairing

/-!
# Integration by parts in the simultaneous translation of a pair

Section 4.1, entropy identity. Keeping u = v − w fixed removes the
singularity from this integration by parts. The result transfers one
derivative from the first member of the pair to the second. In
particular the mixed gradient term gives exactly the quadratic reaction
integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau.Conservation

private theorem integrable_translated_mul {f g : Vel → ℝ} (hf : Decays f) (hg : Decays g)
    (u : Vel) : Integrable (fun w => f (u + w) * g w) := by
  obtain ⟨C, _, hC⟩ := hg.bounded.bound
  exact (hf.integrable.comp_add_left u).mul_bdd (c := C) hg.continuous.aestronglyMeasurable
    (.of_forall fun v => hC v)

namespace Field

variable {f g : Vel → ℝ} {df dg : Fin 3 → Vel → ℝ} (hf : Field f df) (hg : Field g dg)
include hf hg

private theorem integral_translated (u : Vel) (k : Fin 3) :
    (∫ w, df k (u + w) * g w + f (u + w) * dg k w) = 0 := by
  have hi := integrable_translated_mul hf.value hg.value u
  have hd (w : Vel) : HasPartial k w (fun y => f (u + y)) (df k (u + w)) := by
    simpa only [HasPartial, add_assoc] using hf.partial_eq k (u + w)
  exact integral_partial_zero hi
    ((integrable_translated_mul (hf.grad k) hg.value u).add
      (integrable_translated_mul hf.value (hg.grad k) u))
    (fun w => (hd w).mul (hg.partial_eq k w))

/-- Transfer one coordinate derivative across a Coulomb pairing. -/
theorem pairing_partial (i j k : Fin 3) :
    pairing i j (df k) g = -pairing i j f (dg k) := by
  have ha := integrable_pairK i j (hf.grad k) hg.value
  have hb := integrable_pairK i j hf.value (hg.grad k)
  let F := fun z => pairWeight (entry i j) (df k) g z + pairWeight (entry i j) f (dg k) z
  let G := fun z : Phase => F (z.1 + (1 : ℝ) • z.2, z.2)
  have hi : Integrable G (volume.prod volume) :=
    (measurePreserving_flight_shear 1).integrable_comp_of_integrable (ha.add hb)
  rw [eq_neg_iff_add_eq_zero, pairing, pairing, ← integral_add ha hb,
    ← integral_flight_shear 1 F, integral_prod _ hi]
  have he (u : Vel) : (∫ w, G (u, w)) = 0 := by
    have ht (w : Vel) : G (u, w) = K u i j *
        (df k (u + w) * g w + f (u + w) * dg k w) := by
      simp only [G, F, one_smul, pairWeight, entry, add_sub_cancel_right, mul_add, mul_assoc]
    simp only [ht, integral_const_mul, hf.integral_translated hg, mul_zero]
  simp only [he, integral_zero]

end Field

namespace Slice

variable {h : Vel → ℝ} (hh : Slice h)
include hh

/-- A smooth decaying distribution defines a field. -/
theorem field : Field h (Conservation.first h) :=
  ⟨hh.value.decays, fun i => (hh.first i).decays, hasPartial_first hh.smooth⟩

/-- Each of its first derivatives defines another such field. -/
theorem field_first (j : Fin 3) :
    Field (Conservation.first h j) (fun i => Conservation.second h i j) :=
  ⟨(hh.first j).decays, fun i => (hh.second i j).decays,
    fun i => hasPartial_second hh.smooth i j⟩

/-- The mixed term when expanding the square in the entropy identity. -/
theorem paired_cross :
    ∑ i, ∑ j, pairing i j (Conservation.first h j) (Conservation.first h i) =
      8 * Real.pi * ∫ v, h v * h v := by
  have he (i j : Fin 3) : pairing i j (Conservation.first h j) (Conservation.first h i) =
      -pairing i j (Conservation.second h i j) h := by
    rw [(hh.field_first j).pairing_partial hh.field i j i, neg_neg]
  have hd := hh.field.paired_div_div_K (ddf := Conservation.second h) hh.field_first
    hh.value.decays
  simp only [he, Finset.sum_neg_distrib, hd, neg_neg]

end Slice
end Landau.Conservation
