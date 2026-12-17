module

public import BoltzmannSoft.Comparison.ExtendedEquivalence
public import BoltzmannSoft.Comparison.Unique

/-!
# Uniqueness for the extended nonnegative collision integrals

Theorem 1 (`theo:main`), §2.3. We apply comparison to the equivalent
form of (1.1), `eq:be`, in which only the accumulated gain and full
quadratic loss are required to be finite along almost every line.

Main declarations `IsMildFixedPoint.unique_extended`,
`IsMildFixedPoint.unique_extended_on_lines` and
`IsMildFixedPoint.unique_extended_spacetime`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft

variable {k : Kernel} {T d : ℝ} {f g : Gas}

/-- The solution constructed by the positive iteration satisfies the
equation with both collision terms interpreted as extended integrals. -/
theorem IsMildFixedPoint.extendedMassMildOn (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : inTime k T) :
    ExtendedMassMildOn k d T f :=
  (hf.conservativeMildOn_global hd hs hT).massMildOn.extended

/-- One exceptional set of lines suffices for the entire slab.
In particular the competitor need not posit a finite frequency
where the density vanishes. -/
theorem IsMildFixedPoint.unique_extended_on_lines (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : inTime k T)
    (hg : ExtendedMassMildOn k d T g) : AgreeOnLines T f g :=
  hf.unique_on_lines hd hs hT hg.massMildOn

/-- Equality almost everywhere on each time slice including time one. -/
theorem IsMildFixedPoint.unique_extended (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : inTime k T)
    (hg : ExtendedMassMildOn k d T g) :
    ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2) :=
  hf.unique hd hs hT hg.massMildOn

/-- Spacetime equality for the extended formulation on the full slab. -/
theorem IsMildFixedPoint.unique_extended_spacetime (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : inTime k T)
    (hg : ExtendedMassMildOn k d T g) :
    (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2)
      =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod volume)]
      (fun p => g p.1 p.2.1 p.2.2) :=
  hf.unique_spacetime hd hs hT hg.massMildOn

end BoltzmannSoft
