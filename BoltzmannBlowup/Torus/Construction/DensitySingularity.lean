module

public import BoltzmannBlowup.Torus.Construction.GainBound
public import BoltzmannBlowup.Torus.Construction.Iteration
public import BoltzmannBlowup.Torus.Construction.Origin

/-!
# Construction through the focusing time and the density singularity

Section 2 (`sec:core`). The weight `W = H + P` of `eq:weights` (2.2) with gain
majorant `P` satisfies the line hypotheses of the abstract positive
iteration: its density is `O(K)` by `eq:plane` (2.4) and its gain is
`O(K² P)` by `eq:gain` (2.6), with `∫₀² K = 3` and `∫₀² K² = 6`. For small
amplitude the positive map `eq:map` (2.7) with the periodic datum `eq:data`
(1.2) has a fixed point on `[0,2]`. It is periodic in position and satisfies
the sandwich `eq:sandwich` (2.8). Its density at the origin diverges as
`t ↑ 1`, the first limit in `eq:sing` (1.3).

Main declarations `W_lineWeight` and `focusing_construction`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The time integral of a bound `C·g(s)` valid away from `s = 1`. -/
private theorem line_bound {F : ℝ → ℝ≥0∞} {g : ℝ → ℝ} {C I : ℝ} (hC : 0 ≤ C)
    (hg0 : ∀ s, 0 ≤ g s) (hgi : IntegrableOn g (Icc 0 2))
    (hI : ∫ s in (0 : ℝ)..2, g s = I)
    (hF : ∀ s ∈ Icc (0 : ℝ) 2, s ≠ 1 → F s ≤ ENNReal.ofReal (C * g s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    ∫⁻ s in Icc 0 t, F s ≤ ENNReal.ofReal (C * I) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 2 := Icc_subset_Icc le_rfl ht.2
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by
    simp [ae_iff]
  calc ∫⁻ s in Icc 0 t, F s ≤ ∫⁻ s in Icc 0 2, ENNReal.ofReal (C * g s) := by
        refine (lintegral_mono_set hsub).trans' (lintegral_mono_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs h1
        exact hF s (hsub hs) h1
    _ = ENNReal.ofReal (∫ s in Icc 0 2, C * g s) :=
        (ofReal_integral_eq_lintegral_ofReal (hgi.const_mul C)
          (Eventually.of_forall fun s => mul_nonneg hC (hg0 s))).symm
    _ = ENNReal.ofReal (C * I) := by
        rw [integral_const_mul, ← hI, intervalIntegral.integral_of_le zero_le_two,
          integral_Icc_eq_integral_Ioc]

/-- The weight `W = H + P` of `eq:weights` (2.2) satisfies the line hypotheses of the
positive iteration with gain majorant `P`. -/
theorem W_lineWeight : ∃ Cρ Cg : ℝ, 0 ≤ Cρ ∧ 0 ≤ Cg ∧ LineWeight W P Cρ Cg := by
  obtain ⟨C1, hC1, hden⟩ := density_estimate
  obtain ⟨C2, hC2, hgain⟩ := gain_estimate
  refine ⟨C1 * 3, C2 * 6, by positivity, by positivity, ?_⟩
  refine ⟨W_borel, W_pos, fun t s x v => W_transported t s x v,
    fun t x v => ⟨(P_pos v).le, le_add_of_nonneg_left (H_pos t x v).le⟩, ?_, ?_⟩
  · intro t ht x v
    exact line_bound hC1.le K_nonneg K_integrableOn integral_K
      (fun s hs hs1 => hden s hs hs1 _) ht
  · intro t ht x v
    have h := line_bound (C := C2 * P v) (by positivity [P_pos v]) (fun s => sq_nonneg (K s))
      K_sq_integrableOn integral_K_sq
      (F := fun s => ∫⁻ p, ENNReal.ofReal
        (W s (flight t s x v) (postV v p.1 p.2.val) * W s (flight t s x v) (postW v p.1 p.2.val))
        ∂collisionMeasure)
      (fun s hs hs1 => (hgain s hs hs1 _ v).trans_eq (by ring_nf)) ht
    exact h.trans_eq (by ring_nf)

/-- The periodic datum is dominated by the weight at time zero. -/
theorem datum_le_W {d : ℝ} (hd : 0 ≤ d) (x v : Vel) : datum d x v ≤ d * W 0 x v :=
  (datum_le_H hd x v).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (P_pos v).le) hd)

/-- §2 of the periodic paper: for small amplitude there is a periodic fixed
point of `eq:map` (2.7) on `[0,2]` with the sandwich `eq:sandwich` (2.8). Its
density at the origin diverges as `t ↑ 1`, both as an extended integral and as a real
Bochner integral of integrable slices. -/
theorem focusing_construction : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : ℝ, 0 < d → d ≤ ε₀ → ∃ f : Gas,
      BorelGas f ∧ slabMap (datum d) f = f ∧ Periodic f ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
        0 ≤ f t x v ∧ f t x v ≤ 2 * d * W t x v ∧
        Real.exp (-(C * d)) * free d t x v ≤ f t x v ∧
        f t x v ≤ free d t x v + C * d ^ 2 * P v) ∧
      Tendsto (fun t => ∫⁻ w, ENNReal.ofReal (f t 0 w)) (𝓝[<] 1) (𝓝 ⊤) := by
  obtain ⟨Cρ, Cg, hCρ, hCg, hω⟩ := W_lineWeight
  refine ⟨1 / (16 * (Cρ + Cg + 1)), by positivity, max (2 * Cρ) (4 * Cg),
    le_max_of_le_left (by positivity), ?_⟩
  intro d hd hds
  have hsmall : 16 * d * (Cρ + Cg + 1) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hds
    linarith
  obtain ⟨f, hb, hfix, hlim, hbd⟩ := exists_slab_solution hω hCρ hCg (datum_continuous d)
    (fun x v => ⟨(datum_pos hd x v).le, datum_le_W hd.le x v⟩) hd hsmall
  have hper := slab_solution_periodic (fun x v k => datum_periodic d x v k) f hfix hlim
  refine ⟨f, hb, hfix, hper, fun t ht x v => ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hbd t ht x v
    refine ⟨h0, h1, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (datum_pos hd _ _).le) h2
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [mul_comm (2 * d), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact le_max_left _ _) hd.le
    · refine h3.trans (add_le_add (le_of_eq rfl) ?_)
      have hP := (P_pos v).le
      have : 4 * d ^ 2 * Cg = 4 * Cg * d ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (sq_nonneg d)) hP
  · refine density_atTop_of_lower hd (Real.exp_pos (-(2 * d * Cρ))) fun t ht w => ?_
    exact (hbd t ⟨ht.1, by linarith [ht.2]⟩ 0 w).2.2.1

end BoltzmannBlowup.Torus
