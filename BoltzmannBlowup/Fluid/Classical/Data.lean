module

public import BoltzmannBlowup.Fluid.Classical.Background

/-!
# Smooth truncated data for the compensated pulse

Section 5, `eq:datum` and `eq:data`. Only the initial data are truncated.
The positive pulse and all its truncations obey the same ordinary and
commuting derivative bounds. The regular summand is controlled using
the velocity decay and its exterior agreement with the Maxwellian.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {ε T T' δ a c : ℝ} {bounded : Bool} {u : Field}
  {G H F : Gas} {J : ℕ → Gas}

/-- Control of a derivative of a nonnegative linear combination. -/
theorem sum_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : 0 ≤ c) (x : E) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z => f z + c * g z) x‖ ≤
      ‖iteratedFDeriv ℝ m f x‖ + c * ‖iteratedFDeriv ℝ m g x‖ := by
  rw [← Pulse.jet_mul_const hg hc]
  change ‖iteratedFDeriv ℝ m (f + fun y => c • g y) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)).contDiffAt
    ((hg.const_smul c).of_le (by simp)).contDiffAt]
  exact norm_add_le _ _

/-- The regular class is closed under compensated superposition. -/
theorem Rapid.combine {f g : Phase → ℝ} (h : Rapid f) (h' : Rapid g) (hc : 0 ≤ c) :
    Rapid (fun z => f z + c * g z) := by
  refine ⟨h.smooth.add (h'.smooth.const_smul c),?_⟩
  intro m k
  obtain ⟨A,hA,ha⟩ := h.bound m k
  obtain ⟨B,hB,hb⟩ := h'.bound m k
  refine ⟨A + c * B,by positivity,fun z => ?_⟩
  refine (mul_le_mul_of_nonneg_left (sum_derivative h.smooth h'.smooth hc z m)
    (pow_nonneg (bracket_pos _).le _)).trans ?_
  rw [mul_add,mul_left_comm _ c]
  exact add_le_add (ha z) (mul_le_mul_of_nonneg_left (hb z) hc)

/-- Combine estimates in the broad and narrow parts of the initial weight. -/
theorem combine_bound {A B D z w : ℝ} {x v : Vel} (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hz : z ≤ A * D * weight ε T 0 x v) (hw : w ≤ B * D * narrow ε T decayP 0 x v) :
    z + c * w ≤ (A + c * B) * D * weight ε T 0 x v := by
  have hh : narrow ε T decayP 0 x v ≤ weight ε T 0 x v :=
    le_add_of_nonneg_right (Real.rpow_nonneg (bracket_pos _).le _)
  exact (add_le_add hz (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hB hD))) hc)).trans_eq (by ring)

/-- Smooth truncated superposition as admissible initial data. -/
theorem data_of_truncations (hG : Rapid (Function.uncurry (G 0)))
    (hR : ∃ R : ℝ, 0 < R ∧ ∀ x v, R ≤ ‖x‖ → G 0 x v = M v)
    (hc : 0 < c) (hi : ∀ x v, F 0 x v = G 0 x v + c * H 0 x v)
    (hs : ∀ n, ContDiff ℝ ∞ (Function.uncurry (J n 0)))
    (hk : ∀ n, HasCompactSupport (Function.uncurry (J n 0)))
    (hle : ∀ n x v, J n 0 x v ≤ H 0 x v)
    (ht : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ x v,
      H 0 x v - J n 0 x v ≤ η * narrow ε T decayP 0 x v)
    (hd : Pulse.DerivativeBounds ε T J) :
    Data ε T F (fun n => G + c • J n) := by
  refine Data.of_joint (fun n => hG.combine (compact_rapid (hs n) (hk n)) hc.le) ?_ ?_ ?_
  · intro η hη
    filter_upwards [ht (η/c) (by positivity)] with n hn
    intro x v
    change |G 0 x v + c * J n 0 x v - F 0 x v| ≤ _
    rw [hi,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hc,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hle n x v))]
    refine (mul_le_mul_of_nonneg_left (hn x v) hc.le).trans ?_
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']
    exact mul_le_mul_of_nonneg_left (Gain.narrow_le_envelope ..) hη.le
  · intro m
    obtain ⟨A,hA,ha⟩ := hG.ordinary ε T m
    obtain ⟨B,hB,hb⟩ := hd.ordinary m
    refine ⟨A+c*B,by positivity,fun n x v => ?_⟩
    exact (sum_derivative hG.smooth (hs n) hc.le (x,v) m).trans
      (combine_bound hc.le hB (pow_nonneg (bracket_pos _).le _) (ha x v) (hb n x v))
  · intro m
    obtain ⟨R,hR,hr⟩ := hR
    obtain ⟨A,hA,ha⟩ := hG.joint hR hr ε T m
    obtain ⟨B,hB,hb⟩ := hd.joint m
    refine ⟨A+c*B,by positivity,fun n x v => ?_⟩
    refine (sum_derivative (transform_smooth hG.smooth ε T x v)
      (transform_smooth (hs n) ε T x v) hc.le 0 m).trans ?_
    simpa only [mul_one] using combine_bound (A := A) hc.le hB zero_le_one
      (by rw [mul_one]; exact ha x v)
      (by rw [mul_one]; exact hb n x v)

/-- The hypotheses for classical regularity hold for the compensated
perturbation produced by §§2–3. -/
theorem data {U B c δ' : ℝ} {w : Field} {A : ℝ → Gas} (hT' : 0 ≤ T')
    (hG : Regular.Background ε T T' δ' u A) (ha : a ∈ Regular.parameters ε)
    (hH : Pulse.Output ε T w bounded δ H)
    (hF : Mild.Perturbation ε T U B c δ bounded (A a) H F) :
    ∃ g : ℕ → Gas, Data ε T F g := by
  obtain ⟨J,hb,hk,hle,ht,hd⟩ := hH.truncations
  obtain ⟨R,hR,hr⟩ := hG.support
  have hz : (0:ℝ) ∈ Icc 0 T' := ⟨le_rfl,hT'⟩
  have hA : Rapid (Function.uncurry (A a 0)) := by
    refine ⟨hG.phase a ha 0 hz,?_⟩
    intro m k
    obtain ⟨C,hC,hc⟩ := hG.velocity m k
    exact ⟨C,hC,hc a ha 0 hz⟩
  exact ⟨_,data_of_truncations hA ⟨R,hR,hr a ha⟩ (Real.exp_pos _) hF.initial
    (fun n => (hb n).smooth 0) hk (fun n x v => (hle n 0 x v).2)
    (fun η hη => (ht η hη).mono fun _ hn => hn 0) hd⟩

end BoltzmannBlowup.Fluid.Classical
