module

public import BoltzmannBlowup.Regularity.FamilyPhase
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Time and phase derivatives with common expressions

In §2.5 after (2.7), `eq:product`, the time and phase derivatives
determine the full derivative. The formula for each evaluation
holds first in the interior, then extends to the closed slab by
continuity. Thus `Family.derivative` keeps the same coefficients for
all kernels and amplitudes, including at the initial boundary.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Regular.Uniform

variable {T : ℝ} {U : Sample → Field}

private theorem single_derivative (hu : Family T U) (h₀ : 0 < T) (hT : T < 1)
    (ht : TimeField T U) (b : Sample) :
    ∃ D : Point → Point →L[ℝ] ℝ, (∀ v, Cascade b.F (fun t z => D (t,z) v)) ∧
      ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase),
        HasFDerivWithinAt (fun q : Point => U b q.1 q.2) (D p) (Icc 0 T ×ˢ univ) p := by
  obtain ⟨V,hV,hv⟩ := ht
  refine ((b.jets hT).linear hT).slab_rule h₀ (hu.single b)
    ⟨V b,hV.single b,hv b⟩ ?_
  intro v
  obtain ⟨W,hW,hw⟩ := hu.phase hT v
  exact ⟨W b,hW.single b,fun t h => hw b t (Ioo_subset_Icc_self h)⟩

private theorem evaluate_parts {u : ℝ} {z : Phase} {F : Field} {a c : ℝ}
    {D : Point →L[ℝ] ℝ} (v : Point)
    (hd : HasFDerivAt (fun q : Point => F q.1 q.2) D (u,z))
    (ha : HasDerivAt (fun s => F s z) a u) (hc : HasLineDerivAt ℝ (F u) c z v.2) :
    D v = v.1 * a + c := by
  have ht' := hd.comp (f := fun s : ℝ => (s,z)) u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u z)
  have ht₁ : HasDerivAt (fun s => F s z) (D (1,0)) u := ht'.hasDerivAt
  have ht : D (1,0) = a := ht₁.unique ha
  have hx' := hd.comp (f := fun y : Phase => (u,y)) z (hasFDerivAt_prodMk_right (𝕜 := ℝ) u z)
  have hx₁ : HasLineDerivAt ℝ (F u) (D (0,v.2)) z v.2 := hx'.hasLineDerivAt v.2
  have hx : D (0,v.2) = c := hx₁.unique hc
  have he : v.1 • ((1,0) : Point) + (0,v.2) = v := by
    exact Prod.ext (by simp) (by simp)
  calc
    D v = D (v.1 • ((1,0) : Point) + (0,v.2)) := congrArg D he.symm
    _ = _ := by rw [map_add,map_smul,ht,hx,smul_eq_mul]

/-- A single formula for each directional evaluation of the full derivative
on the slab, valid for all admissible solutions. -/
theorem Family.derivative (hu : Family T U) (h₀ : 0 < T) (hT : T < 1)
    (ht : TimeField T U) :
    ∃ D : Sample → Point → Point →L[ℝ] ℝ, (∀ v, Family T (fun b t z => D b (t,z) v)) ∧
      ∀ b, ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase),
        HasFDerivWithinAt (fun q : Point => U b q.1 q.2) (D b p) (Icc 0 T ×ˢ univ) p := by
  choose D hD hd using single_derivative hu h₀ hT ht
  obtain ⟨V,hV,hv⟩ := ht
  refine ⟨D,fun v => ?_,hd⟩
  obtain ⟨W,hW,hw⟩ := hu.phase hT v.2
  have hA := (Family.scale v.1 hV).add hW
  refine Family.agree hA (fun b => hD b v) ?_
  intro b t ht z
  have hi : EqOn (fun p : Point => D b p v)
      (fun p : Point => v.1 * V b p.1 p.2 + W b p.1 p.2) (Ioo 0 T ×ˢ univ) := by
    rintro ⟨u,y⟩ hp
    have hy := Ioo_subset_Icc_self hp.1
    have h := (hd b (u,y) ⟨hy,mem_univ y⟩).hasFDerivAt (slab_mem_nhds hp.1 y)
    exact evaluate_parts (F := U b) v h (hv b u hp.1 y) (hw b u hy y)
  have hc := ((hD b v).tame (b.jets hT) hT).cont
  have hcl : closure (Ioo 0 T ×ˢ (univ : Set Phase)) = Icc 0 T ×ˢ univ := by
    rw [closure_prod_eq,closure_Ioo h₀.ne,closure_univ]
  exact hi.of_subset_closure hc (hA.tame hT b).cont
    (fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩) hcl.symm.subset (show (t,z) ∈ Icc 0 T ×ˢ univ from
      ⟨ht,mem_univ _⟩)

end BoltzmannBlowup.Regular.Uniform
