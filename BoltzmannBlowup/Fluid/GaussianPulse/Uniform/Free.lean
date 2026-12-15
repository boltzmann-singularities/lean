module

public import BoltzmannBlowup.Fluid.GaussianPulse.Matching
public import BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Slice
public import BoltzmannBlowup.Fluid.GaussianPulse.Preparation.Tail
public import BoltzmannBlowup.Fluid.Current.Incoming

/-!
# Current norms for Gaussian upper truncations

For §6.1 (`eq:free`), the current comparison needs finite spatial energy
on each time slice of every upper truncation. The Gaussian precludes
compact spatial support. Instead, the current of a finite segment is the
difference of two currents already controlled by the full series estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace BoltzmannBlowup.Fluid.GaussianPulse.Uniform

open Pulse

variable {ε T d : ℝ} {S : Packets} {N : ℕ} {w : Field}

/-- Subtracting two tails of the free current gives the exact finite sum.
Both velocity integrals exist at every spatial point before focusing. -/
theorem segment_current (hε : 0 < ε) {j : ℕ} (h₀ : Current.Free ε T (series ε T S d N))
    (h₁ : Current.Free ε T (series ε T S d (N+j))) (t : ℝ) (ht : t ∈ Ico 0 T) :
    current ε (segment ε T S d N j) t =
      current ε (series ε T S d N) t - current ε (series ε T S d (N+j)) t := by
  have he := series_sub_segment hε T S d N j
  rw [show segment ε T S d N j = series ε T S d N - series ε T S d (N+j) by
    rw [← he,sub_sub_cancel]]
  funext x
  simp only [current,Pi.sub_apply,sub_smul]
  rw [integral_sub ((h₀.slice t ht).momentum_integrable x)
    ((h₁.slice t ht).momentum_integrable x),smul_sub]

/-- For every sufficiently late start, the full Gaussian series and all its
finite segments have the velocity domination and current norms of §6.1. -/
theorem free (hε : 0 < ε) (hT : 0 < T) (hw : Profile T w)
    (hS : Slow S) (hp : Tracks T w S) (b : Bool) :
    ∀ᶠ N in atTop, Current.Free ε T (series ε T S (exponent b) N) ∧
      ∀ j, Current.Free ε T (segment ε T S (exponent b) N j) := by
  have hf : ∀ᶠ N in atTop, Current.Free ε T (series ε T S (exponent b) N) := by
    filter_upwards [current_slice S hε T b,matching hS hp hε hT hw b] with N hs hm
    exact ⟨hs,fun t ht => hm.1 t ht.2⟩
  filter_upwards [Data.eventually_valid S,eventually_forall_ge_atTop.mpr hf] with N hn he
  have h₀ := he N le_rfl
  refine ⟨h₀,fun j => ⟨fun _ ht => (hn.slices hε (exponent_upper b) ht).2 j,?_⟩⟩
  intro t ht
  have h₁ := he (N+j) (Nat.le_add_right N j)
  rw [segment_current hε h₀ h₁ t ht]
  exact (h₀.mem t ht).sub (h₁.mem t ht)

end BoltzmannBlowup.Fluid.GaussianPulse.Uniform
