module

public import Boltzmann.Geometry.PrincipalUniform

/-!
# The principal inequality for the regularised equation

Section 4, Proposition 3 (`prop:uniform`), equation `eq:principal`.
The conclusion `noncutoff_principal` holds for any finite Euclidean
vector, with a uniform constant independent of its dimension. We keep the
fixed-regularisation frequency separate. It multiplies only the difference
between the squared barrier and the squared norm of the vector.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Geometry Fixed Set

namespace Principal

/-- Recover the actual pairing from its compensated version. All dependence
on the fixed angular cutoff is confined to the barrier gap. -/
theorem reduction {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p γ θ J C D : ℝ} {n : ℕ} {f B : Vel → ℝ} {G : ι → Vel → ℝ}
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (hp : 3 < p) (hl : -3 < θ)
    (hu : θ ≤ 0) (hγ : -3 < γ) (hn : 0 < n)
    (ha : RadialControl (radialApprox γ n) θ J)
    (hf : Continuous f) (h₀ : ∀ z, 0 ≤ f z) (ht : Tail p C f)
    (hG : ∀ i, Continuous (G i)) (hb : ∀ w, ‖pack G w‖ ≤ B w)
    (hD : 0 ≤ D) (hd : ∀ w, B w ≤ D * bracket w ^ (-p)) (x v : Vel) :
    Integrable (balance (radialApprox γ n) f G B x v) (sampleLaw μ) ∧
    (∑ i, 2 * G i v * carleman (radialApprox γ n) μ f (G i) v) +
      dissipation γ μ n f G x v ≤
      (∫ u, balance (radialApprox γ n) f G B x v u ∂sampleLaw μ) +
        frequencyCoeff p θ J μ * C * (B v ^ 2 - ‖pack G v‖ ^ 2) := by
  have hg := gainRate_integral hμ hp hl hu ha ht hf.measurable v
  have htail (i : ι) : Tail p D (G i) :=
    ⟨hD, fun w => (abs_le_pack G w i).trans ((hb w).trans (hd w))⟩
  have hi (i : ι) := integrable_term hp hl hu hμ ha ht (htail i)
    hf.measurable (hG i).measurable v
  have hc := loss_le_gain hγ (Nat.cast_pos.mpr hn) h₀ v

  have hbound (w : Vel) : ‖pack G w‖ ≤ D :=
    (hb w).trans ((hd w).trans (mul_le_of_le_one_right hD
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith))))
  have hdiss := dissipative_integrable ha.measurable hf.measurable hG hbound hg.integrable hc
  obtain ⟨hbal, he⟩ := balance_integral hμ hG hi hdiss hg.integrable B x
  refine ⟨hbal, ?_⟩
  rw [he]
  have hgap := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hb v) 2)
  linarith only [mul_le_mul_of_nonneg_right hg.le hgap]

end Principal

open Principal

/-- Equation `eq:principal`. The uniform cost is proportional to the partner
bound Cf and the squared barrier. The coefficient D may depend on n, and its
term vanishes at exact contact. -/
theorem noncutoff_principal {p γ s : ℝ} (hp : Parameters p γ s true) (A : AngularLaw s true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ D : ℝ, 0 ≤ D ∧
    ∀ {ι : Type*} [Fintype ι] {t M K ε Cf : ℝ} {x v : Vel} {f : Vel → ℝ} {G : ι → Vel → ℝ},
    t ∈ Icc (0 : ℝ) 2 → t ≠ 1 → 0 < M → 0 < K → 0 < ε → K * ε ≤ 1 → 0 ≤ Cf →
    Continuous f → (∀ z, 0 ≤ f z) → (∀ z, f z ≤ Cf * W p t x z) →
    (∀ i, Continuous (G i)) →
    (∀ w, ‖pack G w‖ ≤ barrier p (eta p γ s) M K ε t x w) →
    let B := barrier p (eta p γ s) M K ε t x v
    (∑ i, (2 * G i v) * carleman (radialApprox γ n) (A.μn n) f (G i) v) +
      dissipation γ (A.μn n) n f G x v ≤
      C * Cf * E (eta p γ s) t x v * B ^ 2 + D * Cf * (B ^ 2 - ‖pack G v‖ ^ 2) := by
  obtain ⟨J, hJ, hj⟩ := radialWord_control hp.γ_gt hp.γ_le 0
  obtain ⟨S, hS, hs⟩ := smallSamples_bound hp A
  obtain ⟨R, hR, hr⟩ := largeSamples_bound hp A (show (0 : ℝ) < 1/16 by norm_num)
  refine ⟨_, uniformCoeff_pos p hJ hS hR, fun n hn => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨D, hD, hd⟩ := radialWord_control_fixed hp.γ_gt hp.γ_le 0 hn'
  refine ⟨_, frequencyCoeff_nonneg hD.le p (min γ 0) (A.μn n), ?_⟩

  intro ι _ t M K ε Cf x v f G ht ht' hM hK hε hκ hC hf h₀ hb hG hw
  have hp₀ : 0 ≤ p := by linarith [hp.p_gt]
  have htail : Tail p Cf f := by
    refine ⟨hC, fun z => ?_⟩
    rw [abs_of_nonneg (h₀ _)]
    exact (hb z).trans (mul_le_mul_of_nonneg_left (W_le_tail hp₀ _ _ _) hC)
  have hsize : 0 ≤ M * Real.exp 9 * ε := by positivity
  have hB (w : Vel) : barrier p (eta p γ s) M K ε t x w ≤
      M * Real.exp 9 * ε * bracket w ^ (-p) :=
    (barrier_bounds hp.eta_lt_one hM.le hε.le hK.le hκ ht p x w).2.trans
      (mul_le_mul_of_nonneg_left (W_le_tail hp₀ _ _ _) hsize)
  have ha : RadialControl (radialApprox γ n) γ J := hj n hn'
  have ha' : RadialControl (radialApprox γ n) (min γ 0) D := hd
  have hθ : -3 < min γ 0 := lt_min hp.γ_gt (by norm_num)
  obtain ⟨hi, he⟩ := reduction (A.ae_mem_n n) (by linarith [hp.p_gt] : 3 < p) hθ
    (min_le_right _ _) hp.γ_gt hn ha' hf h₀ htail hG hw hsize hB x v
  have hshape := shape_barrier hp₀ hp.eta_nonneg hp.eta_lt_one hM hK hε hκ ht x v
  have hu := uniform_bound (A.ae_mem_n n) ha h₀ hC hb hshape hw
    (loss_le_gain hp.γ_gt hn' h₀ v) hi hS.le hR.le
    (zero_le_one.trans (one_le_E _ _ _ _)) (hs n t ht ht' x v) (hr n t ht ht' x v)
  exact he.trans (add_le_add_left hu _)

end Boltzmann
