module

public import BoltzmannBlowup.Fluid.Current.Rescaled
public import BoltzmannBlowup.Fluid.Pulse.Superposition
public import BoltzmannBlowup.Fluid.Space.Cutoff

/-!
# Free slices with finite current norm, including each upper truncation

In §6.1, `eq:error` and the subsequent moment estimates can be
compared for all pulse cutoffs. For a finite sum use compact phase
support. For the full pulse the infinite sum is handled by `eq:free`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Current

variable {ε T t : ℝ} {H : Gas}

/-- A smooth compactly supported phase function has all the needed moments. -/
theorem compact_slice (hs : ContDiff ℝ ∞ (Function.uncurry (H t)))
    (hc : HasCompactSupport (Function.uncurry (H t))) : Slice H t := by
  have hk : IsCompact (tsupport (Function.uncurry (H t))) := hc
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn
    (show Continuous (fun p : Phase => p.2) from continuous_snd).continuousOn
  refine slice_of_support (F := H) (t := t) hs (fun _ => ⟨D+1,fun x v _ hv => ?_⟩)
  refine image_eq_zero_of_notMem_tsupport (f := Function.uncurry (H t)) (x := (x,v)) ?_
  intro he
  have hl : ‖v‖ ≤ D := hD (x,v) he
  linarith only [hl,hv]

/-- Integrating out velocities preserves compact spatial support. -/
theorem compact_moment (hc : HasCompactSupport (Function.uncurry (H t))) (ε : ℝ) :
    HasCompactSupport (current ε H t) := by
  have hk : IsCompact (tsupport (Function.uncurry (H t))) := hc
  apply HasCompactSupport.of_support_subset_isCompact (hk.image continuous_fst)
  intro x hx
  by_contra he
  have hz (v) : H t x v = 0 :=
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry (H t)) (x := (x,v))
      (fun h => he ⟨(x,v),h,rfl⟩)
  exact hx (by simp [current,hz])

/-- The two inputs for the current estimate apart from the smallness bounds. -/
structure Free (ε T : ℝ) (H : Gas) : Prop where
  /-- Integrability of all spatial jets on bounded sets in position. -/
  slice : ∀ t ∈ Ico 0 T, Slice H t
  /-- The free current on each slice has finite spatial energy norm. -/
  mem : ∀ t ∈ Ico 0 T, MemX (current ε H t)

/-- The full infinite series from §3 supplies the free inputs. -/
theorem Free.of_output {δ : ℝ} {u : Field} {b : Bool} (h : Pulse.Output ε T u b δ H) :
    Free ε T H :=
  ⟨fun _ ht => pulse_slice h ht.2,fun _ ht => h.current_mem _ ht.2⟩

/-- Include every finite sum of shells, without any uniform support requirement. -/
theorem Free.of_cut {S : Pulse.Packets} {N : ℕ} (hε : 0 < ε) (h : Pulse.ReadyFrom S N)
    (T d : ℝ) (J : ℕ) : Free ε T (Pulse.cut ε T S d N J) := by
  have hc := Pulse.cut_compact hε T S d N J
  have hs (t) := compact_slice (h.cut_smooth ε T d J t) (hc t)
  exact ⟨fun t _ => hs t,fun t _ =>
    memX_of_compact ((hs t).current_smooth ε) (compact_moment (hc t) ε)⟩

end BoltzmannBlowup.Fluid.Current
