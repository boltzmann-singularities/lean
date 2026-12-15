module

public import BoltzmannBlowup.Fluid.Conclusion.Ready
public import BoltzmannBlowup.Fluid.Parabolic.Main

/-!
# Passing to one common sequence

The diagonal extraction of §6 after `eq:diff` uses a positive
accuracy d tending to zero. The error bounds are uniform over the
three choices at each scale, so the same sequence works for all of
them.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Parabolic

/-- A convenient choice of accuracy at the nth stage. -/
def accuracy (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

/-- Strict positivity of the tolerances. -/
theorem accuracy_pos (n : ℕ) : 0 < accuracy n := by unfold accuracy; positivity

/-- The tolerances go to zero. -/
theorem accuracy_limit : Tendsto accuracy atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Diagonal selection from a sequence of right neighbourhoods of zero. -/
theorem decreasing_selection {P : ℕ → ℝ → Prop}
    (h : ∀ n, ∀ᶠ x in 𝓝[>] (0:ℝ), P n x) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ n, P n (ε n) := by
  have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hex (n) (x : ℝ) : ∃ y > (0:ℝ), y < accuracy n ∧ (0 < x → y < x) ∧ P n y := by
    obtain ⟨y,hy,h₁,h₂,h₃⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioi (0:ℝ)
      from self_mem_nhdsWithin).and
      ((h₀.eventually_lt_const (accuracy_pos n)).and
        ((h₀.eventually_lt_const (show 0 < if 0 < x then x else 1 by split <;> positivity)).and
        (h n)))).exists
    exact ⟨y,hy,h₁,fun hx => by simpa only [ite_eq_left hx] using h₂,h₃⟩
  choose f hf hg hd hp using hex
  let e : ℕ → ℝ := Nat.rec (f 0 1) (fun n y => f (n+1) y)
  have he (n) : 0 < e n ∧ e n < accuracy n ∧ P n (e n) := by
    cases n with
    | zero => exact ⟨hf 0 1,hg 0 1,hp 0 1⟩
    | succ n => exact ⟨hf _ (e n),hg _ (e n),hp _ (e n)⟩
  exact ⟨e,fun n => (he n).1,strictAnti_nat_of_succ_lt (fun n => hd (n+1) (e n) (he n).1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds accuracy_limit
      (fun n => (he n).1.le) (fun n => (he n).2.1.le),fun n => (he n).2.2⟩


variable {ε : ℕ → ℝ} {F : ℕ → Gas} {T : ℝ} {u : Field}

private theorem error_tendsto (hε : Tendsto ε atTop (𝓝 0)) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n => ε n ^ k + accuracy n) atTop (𝓝 0) := by
  simpa only [zero_pow hk,add_zero] using (hε.pow k).add accuracy_limit

/-- The three limits of (i)–(ii) for any sequence satisfying the fixed-scale bounds. -/
theorem prepared (hT : 0 < T) (hu : NS T u) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, Ready (ε n) T (S T n) (accuracy n) (rescaled u n) (F n)) :
    PreparedFamily ε T u F := by
  have hp n := preparation_of_bound hT hu (h n).phase_bound
  have h₃ := error_tendsto hε (by decide : 3 ≠ 0)
  refine ⟨fun n => (h n).initial,fun n => (h n).solution,fun n => (h n).trace,
    energy_integrable hT hu,?_,fun n => (hp n).integrable,?_,?_⟩
  · have he := energy_limit u
    have hm := error_tendsto hε (by decide : 2 ≠ 0)
    have hm' := he.sub hm
    have hp' := he.add hm
    rw [sub_zero] at hm'
    rw [add_zero] at hp'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hm' hp' (fun n => ?_) (fun n => ?_)
    · linarith only [(abs_le.mp (h n).entropy_bound).1]
    · linarith only [(abs_le.mp (h n).entropy_bound).2]
  · have hl := h₃.add (discrepancy_limit hT hu)
    rw [add_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => Moments.phaseNorm_nonneg _ _) (fun n => (hp n).le)
  · intro s hS η hη
    filter_upwards [(S_limit T).eventually_const_lt hS,uniform hT hu hS (half_pos hη),
      h₃.eventually_lt_const (half_pos hη),
      (error_tendsto hε (by decide : 4 ≠ 0)).eventually_lt_const hη] with n ht ho h₁ h₂
    intro t hx x
    obtain ⟨hd,hv⟩ := (h n).transport t ⟨hx.1,hx.2.trans ht.le⟩ x
    have hu' := ho t hx x
    refine ⟨hd.trans h₂.le,?_⟩
    rw [← dist_eq_norm] at hv hu' ⊢
    exact (dist_triangle _ _ _).trans ((add_le_add (hv.trans h₁.le) hu').trans_eq (add_halves _))

end BoltzmannBlowup.Fluid
