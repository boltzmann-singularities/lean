module

public import BoltzmannBlowup.Torus.Datum.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Velocity derivatives of the spatial Fourier coefficients of the datum

The `k`-th spatial Fourier coefficient of the datum `eq:data` (1.2) is
`ε e^{2πi k·v} amp(π²|k|², v)`, see `eq:gauss` (2.1), with the amplitude

  `amp λ v = B(V) (π/A(V))^{3/2} e^{-λ/A(V)}`.

Every velocity derivative through order four is bounded, uniformly in
`λ ≥ 0`, by the majorant `B(V) A(V)^{-3/2} e^{-λ/(2A(V))}`: derivatives of
the symbols `B`, `A^{-3/2}`, `1/A` cost nothing, and each derivative of
`e^{-λ/A}` costs a factor `λ/A`, absorbed by halving the exponent.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Nat RealInnerProductSpace ContDiff Real

namespace BoltzmannBlowup.Torus

/-- The amplitude `B(V) (π/A(V))^{3/2} e^{-λ/A(V)}` of the spatial Fourier
coefficients of (1.2) at `λ = π²|k|²`. -/
def amp (lam : ℝ) (v : Vel) : ℝ := B v * (π / A v) ^ (3 / 2 : ℝ) * Real.exp (-(lam / A v))

/-- The majorant `B(V) A(V)^{-3/2} e^{-λ/(2A(V))}` of the derivatives of `amp`. -/
def ampMajor (lam : ℝ) (v : Vel) : ℝ :=
  B v * A v ^ (-(3 / 2 : ℝ)) * Real.exp (-(lam / (2 * A v)))

/-! ### Symbols: positive functions whose derivatives are bounded by themselves -/

/-- A smooth positive function `h` with `‖Dⁿh‖ ≤ K h` for `n ≤ 4`. -/
structure Sym (h : Vel → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ h
  /-- Positivity. -/
  pos : ∀ v, 0 < h v
  /-- Derivatives through order four are bounded by the function. -/
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, n ≤ 4 → ∀ v, ‖iteratedFDeriv ℝ n h v‖ ≤ K * h v

/-- Symbols are stable under pointwise equality. -/
theorem Sym.congr {f g : Vel → ℝ} (hf : Sym f) (h : ∀ v, f v = g v) : Sym g := by
  have : f = g := funext h
  exact this ▸ hf

/-- Positive constants are symbols. -/
private theorem sym_const {c : ℝ} (hc : 0 < c) : Sym fun _ => c := by
  refine ⟨contDiff_const, fun _ => hc, 1, zero_le_one, fun n _ v => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hc.le, one_mul]
  · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]; positivity

/-- Sums of symbols. -/
theorem Sym.add {f g : Vel → ℝ} (hf : Sym f) (hg : Sym g) : Sym fun v => f v + g v := by
  obtain ⟨K₁, hK₁, h₁⟩ := hf.bound
  obtain ⟨K₂, hK₂, h₂⟩ := hg.bound
  refine ⟨hf.smooth.add hg.smooth, fun v => add_pos (hf.pos v) (hg.pos v), max K₁ K₂,
    le_max_of_le_left hK₁, fun n hn v => ?_⟩
  have e := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := v)
    (hf.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
  change ‖iteratedFDeriv ℝ n (f + g) v‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := hf.pos v; have := hg.pos v
  calc _ ≤ K₁ * f v + K₂ * g v := add_le_add (h₁ n hn v) (h₂ n hn v)
    _ ≤ max K₁ K₂ * f v + max K₁ K₂ * g v := by gcongr <;> simp
    _ = _ := by ring

/-- Products of symbols. -/
theorem Sym.mul {f g : Vel → ℝ} (hf : Sym f) (hg : Sym g) : Sym fun v => f v * g v := by
  obtain ⟨K₁, hK₁, h₁⟩ := hf.bound
  obtain ⟨K₂, hK₂, h₂⟩ := hg.bound
  refine ⟨hf.smooth.mul hg.smooth, fun v => mul_pos (hf.pos v) (hg.pos v), 16 * K₁ * K₂,
    by positivity, fun n hn v => ?_⟩
  have hfv := hf.pos v; have hgv := hg.pos v
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth v (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ *
        ‖iteratedFDeriv ℝ (n - i) g v‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K₁ * f v) * (K₂ * g v) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact h₁ i (hi'.trans hn) v
        · exact h₂ (n - i) ((Nat.sub_le n i).trans hn) v
    _ = (2 : ℝ) ^ n * (K₁ * K₂) * (f v * g v) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this]; ring
    _ ≤ 16 * K₁ * K₂ * (f v * g v) := by
        have : (2 : ℝ) ^ n ≤ 16 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hn
            _ = 16 := by norm_num
        have : 0 ≤ K₁ * K₂ * (f v * g v) := by positivity
        nlinarith

/-- Composition with a one-variable function, using its rescalings at each point. -/
theorem Sym.comp {u f : Vel → ℝ} (hu : Sym u) (hf : ContDiff ℝ ∞ f) (hfpos : ∀ v, 0 < f v)
    {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ v₀, ∃ G : ℝ → ℝ, ContDiffOn ℝ ∞ G (Ioi 0) ∧ (∀ v, G ((u v₀)⁻¹ * u v) = f v) ∧
      ∀ i : ℕ, i ≤ 4 → ‖iteratedDeriv i G 1‖ ≤ c * f v₀) : Sym f := by
  obtain ⟨K, hK, hb⟩ := hu.bound
  set D := max K 1
  have hD1 : 1 ≤ D := le_max_right _ _
  refine ⟨hf, hfpos, 24 * c * D ^ 4, by positivity, fun n hn v₀ => ?_⟩
  obtain ⟨G, hGc, hGe, hGb⟩ := hG v₀
  have ht₀ := hu.pos v₀
  set ũ : Vel → ℝ := fun v => (u v₀)⁻¹ * u v with hũ
  have hfe : f = G ∘ ũ := funext fun v => (hGe v).symm
  have hũc : ContDiff ℝ ∞ ũ := contDiff_const.mul hu.smooth
  have hũ1 : ũ v₀ = 1 := inv_mul_cancel₀ ht₀.ne'
  have hrange : range ũ ⊆ Ioi 0 := by
    rintro _ ⟨v, rfl⟩; exact mul_pos (inv_pos.mpr ht₀) (hu.pos v)
  have h := norm_iteratedFDeriv_comp_le' (n := n) hrange (uniqueDiffOn_Ioi 0) hGc hũc
    (by exact_mod_cast le_top) v₀ (C := c * f v₀) (D := D) ?_ ?_
  · rw [show iteratedFDeriv ℝ n f v₀ = iteratedFDeriv ℝ n (G ∘ ũ) v₀ by rw [hfe]]
    refine h.trans ?_
    have hfac : (n ! : ℝ) ≤ 24 := by
      have : n ! ≤ 4 ! := Nat.factorial_le hn
      exact_mod_cast this
    have hDn : D ^ n ≤ D ^ 4 := pow_le_pow_right₀ hD1 hn
    have := hfpos v₀
    calc (n ! : ℝ) * (c * f v₀) * D ^ n ≤ 24 * (c * f v₀) * D ^ 4 := by gcongr
      _ = _ := by ring
  · intro i hi
    rw [hũ1, iteratedFDerivWithin_of_isOpen i isOpen_Ioi (show (1 : ℝ) ∈ Ioi 0 from one_pos),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hGb i (hi.trans hn)
  · intro i hi1 hin
    have e : ũ = (u v₀)⁻¹ • u := rfl
    rw [e, iteratedFDeriv_const_smul_apply (hu.smooth.contDiffAt.of_le
      (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht₀).le]
    calc (u v₀)⁻¹ * ‖iteratedFDeriv ℝ i u v₀‖ ≤ (u v₀)⁻¹ * (K * u v₀) :=
          mul_le_mul_of_nonneg_left (hb i (hin.trans hn) v₀) (inv_pos.mpr ht₀).le
      _ = K := by field_simp
      _ ≤ D := le_max_left _ _
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)

/-- Real powers of symbols. -/
theorem Sym.rpow {u : Vel → ℝ} (hu : Sym u) (p : ℝ) : Sym fun v => u v ^ p := by
  set c := ∑ i ∈ Finset.range 5, |(descPochhammer ℝ i).eval p|
  refine hu.comp (hu.smooth.rpow_const_of_ne fun v => (hu.pos v).ne')
    (fun v => Real.rpow_pos_of_pos (hu.pos v) p) (c := c)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v₀ => ?_
  have ht₀ := hu.pos v₀
  refine ⟨fun s => u v₀ ^ p * s ^ p, ?_, fun v => ?_, fun i hi => ?_⟩
  · exact contDiffOn_const.mul fun s hs =>
      (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hs)).contDiffWithinAt
  · beta_reduce
    rw [Real.mul_rpow (inv_pos.mpr ht₀).le (hu.pos v).le, Real.inv_rpow ht₀.le, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos ht₀ p).ne', one_mul]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const,
      Real.one_rpow, mul_one, norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht₀ p).le,
      mul_comm c, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht₀ p).le
    exact Finset.single_le_sum (f := fun i => |(descPochhammer ℝ i).eval p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))

/-- Iterated derivatives of the logarithm at one. -/
private theorem iteratedDeriv_log_one (i : ℕ) (hi : 0 < i) (hi4 : i ≤ 4) :
    ‖iteratedDeriv i Real.log 1‖ ≤ 6 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply, Real.deriv_log', iter_deriv_inv]
  simp only [one_zpow, mul_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_natCast]
  have : j ! ≤ 3 ! := Nat.factorial_le (by omega)
  have h6 : (3 ! : ℝ) = 6 := by norm_num [Nat.factorial]
  exact_mod_cast (show (j ! : ℝ) ≤ 6 from h6 ▸ by exact_mod_cast this)

/-- Logarithms of symbols that are at least `e`. -/
theorem Sym.log {u : Vel → ℝ} (hu : Sym u) (h1 : ∀ v, 1 ≤ Real.log (u v)) :
    Sym fun v => Real.log (u v) := by
  refine hu.comp (hu.smooth.log fun v => (hu.pos v).ne')
    (fun v => zero_lt_one.trans_le (h1 v)) (c := 6) (by norm_num) fun v₀ => ?_
  have ht₀ := hu.pos v₀
  refine ⟨fun s => Real.log (u v₀) + Real.log s, ?_, fun v => ?_, fun i hi => ?_⟩
  · exact contDiffOn_const.add (Real.contDiffOn_log.mono fun s hs => ne_of_gt hs)
  · beta_reduce
    rw [Real.log_mul (inv_pos.mpr ht₀).ne' (hu.pos v).ne', Real.log_inv]; ring
  · have hl := h1 v₀
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [iteratedDeriv_zero, Real.log_one, add_zero, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans_le hl)]
      linarith
    · rw [iteratedDeriv_const_add hi0]
      exact (iteratedDeriv_log_one i hi0 hi).trans (by linarith)

/-- The base symbol `1 + |v|²`. -/
private theorem sym_q : Sym fun v : Vel => 1 + ‖v‖ ^ 2 := by
  obtain ⟨L, hLdef⟩ : ∃ L : Vel →L[ℝ] Vel →L[ℝ] ℝ, L = (2 : ℝ) • innerSL ℝ := ⟨_, rfl⟩
  have hfd : fderiv ℝ (fun v : Vel => 1 + ‖v‖ ^ 2) = fun v => L v := by
    funext v
    rw [((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1).fderiv, hLdef]
    ext w; simp; rfl
  have hfd2 : fderiv ℝ (fderiv ℝ (fun v : Vel => 1 + ‖v‖ ^ 2)) = fun _ => L := by
    rw [hfd]; funext v; exact L.fderiv
  have hLv : ∀ v, ‖L v‖ = 2 * ‖v‖ := by
    intro v
    rw [hLdef, smul_apply, norm_smul, innerSL_apply_norm,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => (hLv v).le
  refine ⟨contDiff_const.add (contDiff_norm_sq ℝ), fun v => by positivity, 2, by norm_num,
    fun n hn v => ?_⟩
  have hv0 := norm_nonneg v
  have hq1 : 2 * ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (by positivity)]
    nlinarith
  | 1 =>
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hfd]
    rw [hLv]; exact hq1
  | m + 2 =>
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hfd2]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [norm_iteratedFDeriv_zero]; nlinarith
    · rw [iteratedFDeriv_const_of_ne hm.ne', Pi.zero_apply, norm_zero]; positivity

/-! ### The symbols of the datum -/

/-- `V` is a symbol. -/
private theorem sym_bracket : Sym bracket :=
  (sym_q.rpow (1 / 2)).congr fun v => by rw [bracket, Real.sqrt_eq_rpow]

/-- `L(V) = log(e + V)` is a symbol. -/
private theorem sym_log : Sym fun v => Real.log (Real.exp 1 + bracket v) := by
  refine ((sym_const (Real.exp_pos 1)).add sym_bracket).log fun v => ?_
  rw [Real.le_log_iff_exp_le (by have := bracket_pos v; positivity)]
  linarith [bracket_pos v]

/-- `B(V)` is a symbol. -/
theorem sym_B : Sym B := by
  refine (((sym_bracket.rpow 3).mul (sym_log.rpow (9 / 10))).rpow (-1)).congr fun v => ?_
  rw [Real.rpow_neg_one, B, profile]
  norm_num [degree, Kernel.constant, κ]

/-- `D(V)` is a symbol. -/
theorem sym_D : Sym D := by
  refine ((sym_bracket.rpow (2 / 3)).mul (sym_log.rpow (1 / 24))).congr fun v => ?_
  rw [D, width]
  norm_num [widthExponent, Kernel.constant, κ]

/-- `A(V)` is a symbol. -/
theorem sym_A : Sym A :=
  ((sym_const one_pos).add (sym_D.mul sym_D)).congr fun _ => by rw [A, sq]

/-- `1/A(V)` is a symbol. -/
private theorem sym_invA : Sym fun v => (A v)⁻¹ :=
  (sym_A.rpow (-1)).congr fun _ => Real.rpow_neg_one _

/-- `B(V) (π/A(V))^{3/2}` is a symbol. -/
private theorem sym_ampFactor : Sym fun v => B v * (π / A v) ^ (3 / 2 : ℝ) :=
  sym_B.mul (((sym_const Real.pi_pos).mul sym_invA).rpow (3 / 2))

/-! ### The Gaussian factor -/

/-- `max(x,1)⁴ e^{-x} ≤ 385 e^{-x/2}` for `x ≥ 0`. -/
private theorem max_pow_mul_exp_le {x : ℝ} (hx : 0 ≤ x) :
    max x 1 ^ 4 * Real.exp (-x) ≤ 385 * Real.exp (-(x / 2)) := by
  have h1 : max x 1 ^ 4 ≤ x ^ 4 + 1 := by
    rcases le_total x 1 with h | h
    · rw [max_eq_right h]; norm_num; positivity
    · rw [max_eq_left h]; linarith
  have h2 : x ^ 4 ≤ 384 * Real.exp (x / 2) := by
    have := Real.pow_div_factorial_le_exp (x := x / 2) (by positivity) 4
    norm_num [Nat.factorial] at this
    nlinarith
  have h3 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by positivity)
  have e : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (-(x / 2))
  have e2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc max x 1 ^ 4 * Real.exp (-x) ≤ (385 * Real.exp (x / 2)) * Real.exp (-x) := by
        gcongr; linarith
    _ = 385 * (Real.exp (x / 2) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
        rw [e]; ring
    _ = _ := by rw [e2]; ring

/-- Derivatives of `e^{-λ/A}` through order four, uniformly in `λ ≥ 0`. -/
theorem gauss_factor_deriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 ≤ lam → ∀ n : ℕ, n ≤ 4 →
    ∀ v : Vel, ‖iteratedFDeriv ℝ n (fun v => Real.exp (-(lam / A v))) v‖ ≤
      C * Real.exp (-(lam / (2 * A v))) := by
  obtain ⟨K, hK, hb⟩ := sym_invA.bound
  set K' := max K 1
  refine ⟨24 * K' ^ 4 * 385, by positivity, fun lam hlam n hn v => ?_⟩
  have hu := sym_invA.pos v
  set f : Vel → ℝ := fun w => lam * (A w)⁻¹
  set g : ℝ → ℝ := fun t => Real.exp (-1 * t)
  have hfe : (fun v => Real.exp (-(lam / A v))) = g ∘ f := by
    funext w; simp only [g, f, Function.comp_apply, div_eq_mul_inv]; ring_nf
  set x := lam * (A v)⁻¹
  have hx : 0 ≤ x := by positivity
  set Dm := K' * max x 1
  have hDm : 1 ≤ Dm := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  have hgc : ContDiff ℝ ∞ g := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hfc : ContDiff ℝ ∞ f := contDiff_const.mul sym_invA.smooth
  have h := norm_iteratedFDeriv_comp_le (n := n) hgc hfc (by exact_mod_cast le_top) v
    (C := Real.exp (-x)) (D := Dm) ?_ ?_
  · rw [hfe]
    refine h.trans ?_
    have hfac : (n ! : ℝ) ≤ 24 := by
      have : n ! ≤ 4 ! := Nat.factorial_le hn
      exact_mod_cast this
    have hDn : Dm ^ n ≤ Dm ^ 4 := pow_le_pow_right₀ hDm hn
    have hmx := max_pow_mul_exp_le hx
    have ex : x / 2 = lam / (2 * A v) := by simp only [x]; field_simp
    rw [ex] at hmx
    calc (n ! : ℝ) * Real.exp (-x) * Dm ^ n ≤ 24 * Real.exp (-x) * Dm ^ 4 := by gcongr
      _ = 24 * K' ^ 4 * (max x 1 ^ 4 * Real.exp (-x)) := by simp only [Dm]; ring
      _ ≤ 24 * K' ^ 4 * (385 * Real.exp (-(lam / (2 * A v)))) := by gcongr
      _ = _ := by ring
  · intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simp only [g]
    rw [iteratedDeriv_exp_const_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    simp [f, x]
  · intro i hi1 hin
    have e : f = lam • fun w => (A w)⁻¹ := rfl
    rw [e, iteratedFDeriv_const_smul_apply (sym_invA.smooth.contDiffAt.of_le
      (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg hlam]
    calc lam * ‖iteratedFDeriv ℝ i (fun w => (A w)⁻¹) v‖ ≤ lam * (K * (A v)⁻¹) :=
          mul_le_mul_of_nonneg_left (hb i (hin.trans hn) v) hlam
      _ = K * x := by ring
      _ ≤ K' * max x 1 := mul_le_mul (le_max_left _ _) (le_max_left _ _) hx (by positivity)
      _ ≤ Dm ^ i := le_self_pow₀ hDm (by omega)

/-! ### The amplitude -/

/-- Smoothness of the amplitude. -/
theorem amp_contDiff (lam : ℝ) : ContDiff ℝ ∞ (amp lam) :=
  sym_ampFactor.smooth.mul (Real.contDiff_exp.comp
    (contDiff_const.div sym_A.smooth fun v => (A_pos v).ne').neg)

/-- Velocity derivatives of the amplitude through order four are bounded by
the majorant, uniformly in `λ ≥ 0`. -/
theorem amp_deriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 ≤ lam → ∀ n : ℕ, n ≤ 4 → ∀ v : Vel,
    ‖iteratedFDeriv ℝ n (amp lam) v‖ ≤ C * ampMajor lam v := by
  obtain ⟨K₁, hK₁, h₁⟩ := sym_ampFactor.bound
  obtain ⟨K₂, hK₂, h₂⟩ := gauss_factor_deriv_le
  refine ⟨16 * K₁ * K₂ * π ^ (3 / 2 : ℝ), by positivity, fun lam hlam n hn v => ?_⟩
  have hE : ContDiff ℝ ∞ fun v => Real.exp (-(lam / A v)) :=
    Real.contDiff_exp.comp (contDiff_const.div sym_A.smooth fun v => (A_pos v).ne').neg
  have hF := sym_ampFactor.smooth
  have hFv := sym_ampFactor.pos v
  have hAv := A_pos v
  have e : amp lam = fun v => (B v * (π / A v) ^ (3 / 2 : ℝ)) * Real.exp (-(lam / A v)) := rfl
  rw [e]
  refine (norm_iteratedFDeriv_mul_le hF hE v (by exact_mod_cast le_top)).trans ?_
  set F := B v * (π / A v) ^ (3 / 2 : ℝ)
  set G := Real.exp (-(lam / (2 * A v)))
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun v => B v * (π / A v) ^ (3 / 2 : ℝ)) v‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun v => Real.exp (-(lam / A v))) v‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K₁ * F) * (K₂ * G) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact h₁ i (hi'.trans hn) v
        · exact h₂ lam hlam (n - i) ((Nat.sub_le n i).trans hn) v
    _ = (2 : ℝ) ^ n * (K₁ * K₂) * (F * G) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this]; ring
    _ ≤ 16 * (K₁ * K₂) * (F * G) := by
        have : (2 : ℝ) ^ n ≤ 16 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hn
            _ = 16 := by norm_num
        have : 0 ≤ K₁ * K₂ * (F * G) := by positivity
        nlinarith
    _ = _ := by
        have : F = π ^ (3 / 2 : ℝ) * (B v * A v ^ (-(3 / 2 : ℝ))) := by
          simp only [F]
          rw [Real.div_rpow Real.pi_pos.le hAv.le, Real.rpow_neg hAv.le]; ring
        rw [this]; unfold ampMajor; ring

end BoltzmannBlowup.Torus
