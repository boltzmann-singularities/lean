module

public import BoltzmannSoft.Phase.Continuity
public import BoltzmannSoft.Regularity.Solution
public import BoltzmannSoft.Conservation.Limit

/-!
# The fixed point is continuous at the critical phase Sobolev exponent

Theorem 1 (`theo:main`, §2.4). The pre-focus equation and the supremum
bound (`eq:sup`, (2.7)) refer to the same nonnegative fixed point.
The theorem `IsMildFixedPoint.sobolev_before` combines them with the
dyadic Fourier estimate in moving coordinates.
-/

@[expose] public section

open Set

namespace BoltzmannSoft

/-- The physical phase density belongs to C([0,1), H^s*) at the endpoint. -/
theorem IsMildFixedPoint.sobolev_before {k : Kernel} {d : ℝ} {f : Gas}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)) :
    PhaseContinuousOn (sobolevIndex k) (fun t z => f t z.1 z.2) (Ico 0 1) :=
  (Regular.preFocus_of_mild hf hc).sobolev_before (fun t _ => hf.1.nonneg t)
    (hf.supremum_majorant hd hs)

end BoltzmannSoft
