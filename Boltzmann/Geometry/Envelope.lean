module

public import Boltzmann.Geometry.LargeCutoff
public import Boltzmann.Geometry.LargeNoncutoff
public import Boltzmann.Geometry.Velocity

/-!
# The common envelope in the two angular regimes

Section 3, Lemma 2 (`lem:geometry`). We use the explicit `E` of the
manuscript for (N). For (C) we add the actual large-jump integral at δ = 0
to this same expression with η = 0. The explicit part already controls
`eq:ordinary`. The estimates `envelope_line_bound` and `envelope_le`
give the two uniform controls on the resulting weight.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped ENNReal

/-- A single envelope for all inequalities of Lemma 2. -/
def envelope (p γ : ℝ) {s : ℝ} {N : Bool} (A : AngularLaw s N) : Gas :=
  if N = true then E (eta p γ s) else fun t x v => E (eta p γ s) t x v +
    (large A.μ 0 p γ (ell p γ s) t x v).toReal

/-- The non-cutoff envelope is the explicit expression used for the transport bound. -/
theorem envelope_noncutoff (p γ : ℝ) {s : ℝ} (A : AngularLaw s true) :
    envelope p γ A = E (eta p γ s) := by simp [envelope]

/-- The envelope dominates the explicit weight. -/
theorem E_le_envelope (p γ : ℝ) {s : ℝ} {N : Bool} (A : AngularLaw s N)
    (t : ℝ) (x v : Vel) : E (eta p γ s) t x v ≤ envelope p γ A t x v := by
  unfold envelope
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Lower bound in Lemma 2. -/
theorem one_le_envelope (p γ : ℝ) {s : ℝ} {N : Bool} (A : AngularLaw s N)
    (t : ℝ) (x v : Vel) : 1 ≤ envelope p γ A t x v :=
  (one_le_E _ _ _ _).trans (E_le_envelope _ _ _ _ _ _)


/-- Convert a finite nonnegative integral estimate into an absolutely
convergent real integral estimate. -/
theorem IntegralBound.toReal_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {C : ℝ} (hf : Measurable f) (hC : 0 ≤ C)
    (h : (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal C) :
    IntegralBound (fun x => (f x).toReal) C μ := by
  have hi := (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable hi, ?_⟩
  rw [integral_toReal hf.aemeasurable (ae_lt_top hf hi)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)

/-- A set-integral version of the explicit envelope bound. -/
theorem E_line_bound {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (y v : Vel) :
    IntegralBound (fun t => E η t (y + t • v) v) (16 / (1 - η))
      (volume.restrict (Icc (0 : ℝ) 2)) := by
  have h₀ : (0 : ℝ) ≤ 2 := by norm_num
  have hi := E_line_integrable hη₀ hη y v
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le h₀).mp hi, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₀]
  exact E_line_integral_le hη₀ hη y v

/-- Uniform line integrability on [0,2] in both regimes. -/
theorem envelope_line_bound {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ y v,
      IntegralBound (fun t => envelope p γ A t (y + t • v) v) C
        (volume.restrict (Icc (0 : ℝ) 2)) := by
  have h : 0 < 16 / (1 - eta p γ s) :=
    div_pos (by norm_num) (sub_pos.mpr hp.eta_lt_one)
  cases N
  · obtain ⟨C, hC, hc⟩ := large_cutoff_line hp A
    refine ⟨_, add_pos h hC, fun y v => ?_⟩
    have hi := IntegralBound.toReal_of_lintegral
      (measurable_large_line A.μ 0 p γ (ell p γ s) y v) hC.le (hc y v)
    simpa only [envelope, Bool.false_eq_true, ite_false] using
      (E_line_bound hp.eta_nonneg hp.eta_lt_one y v).add hi
  · rw [envelope_noncutoff]
    exact ⟨_, h, E_line_bound hp.eta_nonneg hp.eta_lt_one⟩


/-- Linear growth in V whenever k ≥ 1. -/
theorem envelope_le {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (A : AngularLaw s N) (hk : 1 ≤ k p γ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      envelope p γ A t x v ≤ C * bracket v := by
  have hη : eta p γ s = 0 := ite_eq_right (Nat.one_le_iff_ne_zero.mp hk)
  cases N
  · obtain ⟨C, hC, hc⟩ := large_cutoff hp A
    refine ⟨4 + C, by positivity, fun t ht x v => ?_⟩
    have hv := bracket_pos v
    have hl := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc t ht x v)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    simp only [envelope, Bool.false_eq_true, ite_false, hη, add_mul]
    exact add_le_add (E_zero_le _ _ _) hl
  · rw [envelope_noncutoff, hη]
    exact ⟨4, by norm_num, fun t _ x v => E_zero_le t x v⟩

/-- Increasing the lower threshold can only decrease the large-jump integral. -/
theorem large_antitone (μ : Measure ℝ) (p γ : ℝ) (l : ℕ) (t : ℝ) (x v : Vel) :
    Antitone (fun δ => large μ δ p γ l t x v) := by
  intro δ δ' hδ
  unfold large jumpIntegral
  refine lintegral_mono fun z => lintegral_mono fun ρ => lintegral_mono fun ω => ?_
  have hL : 0 ≤ L x v := zero_le_one.trans (le_max_left _ _)
  dsimp only
  split
  · rename_i h
    rw [ite_eq_left (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ hL) h)]
  · exact zero_le

/-- Equation `eq:ordinary` with the common envelope. -/
theorem ordinary_envelope {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, (k p γ s = 0 → t ≠ 1) → ∀ x v,
      IntegralBound (ordinary γ (sigma p γ s N) (ell p γ s) p t x v)
        (C * envelope p γ A t x v) volume := by
  have hc := ordinaryCoeff_nonneg p γ (sigma p γ s N) (eta p γ s) (ell p γ s)
  refine ⟨_, add_pos_of_pos_of_nonneg zero_lt_one hc, fun t ht ht' x v => ?_⟩
  apply (ordinary_estimate hp ht ht' x v).trans
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (E_le_envelope _ _ _ _ _ _)
    (zero_le_one.trans (one_le_E _ _ _ _)) (by positivity)


/-- Equation `eq:large` with the common envelope. This includes δ = 0
in (C) and does not require an upper bound on δ. -/
theorem large_envelope {p γ s δ : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (A : AngularLaw s N) (hδ : 0 ≤ δ) (hδ' : N = true → 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, (k p γ s = 0 → t ≠ 1) → ∀ x v,
      large A.μ δ p γ (ell p γ s) t x v ≤ ENNReal.ofReal (C * envelope p γ A t x v) := by
  cases N
  · obtain ⟨C, _, hc⟩ := large_cutoff hp A
    refine ⟨1, zero_lt_one, fun t ht _ x v => ?_⟩
    apply (large_antitone A.μ p γ (ell p γ s) t x v hδ).trans
    have he := zero_le_one.trans (one_le_E (eta p γ s) t x v)
    have hi := (lt_of_le_of_lt (hc t ht x v) ENNReal.ofReal_lt_top).ne
    simp only [envelope, Bool.false_eq_true, ite_false, one_mul,
      ENNReal.ofReal_add he ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hi]
    exact le_add_of_nonneg_left zero_le
  · rw [envelope_noncutoff]
    exact large_noncutoff hp A (hδ' rfl)

end Boltzmann.Geometry
