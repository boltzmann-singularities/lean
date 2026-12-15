module

public import BoltzmannBlowup.Torus.Datum.Symbol

/-!
# Weighted symbol estimates for the amplitude of the datum (`eq:data`)

A sharpening of `Datum.Symbol`: every velocity derivative of order
`n ≤ 6` of the amplitude `amp λ` gains the factor `V^{-n}`,

  `‖Dⁿ amp λ (v)‖ V^n ≤ C B(V) A(V)^{-3/2} e^{-λ/(2A(V))}`,

uniformly in `λ ≥ 0` (`fourierFree_amp_deriv_le`). This is the classical symbol
calculus `S^m`: the class `fourierFree_Sym` of smooth positive functions with
`‖Dⁿh‖ V^n ≤ K h` for `n ≤ 6` is stable under sums, products, real powers,
logarithms, and contains `1 + |v|²`. Each amplitude derivative thus costs `O(V^{-1})`, as
used in the proof of the free decay (4.4), `eq:initfour`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Nat RealInnerProductSpace ContDiff Real

namespace BoltzmannBlowup.Torus

/-- A smooth positive function `h` with `‖Dⁿh(v)‖ V^n ≤ K h(v)` for `n ≤ 6`
(a classical symbol). -/
private structure fourierFree_Sym (h : Vel → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ h
  /-- Positivity. -/
  pos : ∀ v, 0 < h v
  /-- Derivatives through order six gain powers of `V`. -/
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, n ≤ 6 → ∀ v,
    ‖iteratedFDeriv ℝ n h v‖ * bracket v ^ n ≤ K * h v

/-- Weighted symbols are stable under pointwise equality. -/
private theorem fourierFree_Sym.congr {f g : Vel → ℝ} (hf : fourierFree_Sym f) (h : ∀ v, f v = g v) :
    fourierFree_Sym g := by
  have : f = g := funext h
  exact this ▸ hf

/-- Positive constants are weighted symbols. -/
private theorem fourierFree_sym_const {c : ℝ} (hc : 0 < c) : fourierFree_Sym fun _ => c := by
  refine ⟨contDiff_const, fun _ => hc, 1, zero_le_one, fun n _ v => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hc.le, pow_zero, one_mul, mul_one]
  · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero, zero_mul]; positivity

/-- Sums of weighted symbols. -/
private theorem fourierFree_Sym.add {f g : Vel → ℝ} (hf : fourierFree_Sym f) (hg : fourierFree_Sym g) :
    fourierFree_Sym fun v => f v + g v := by
  obtain ⟨K₁, hK₁, h₁⟩ := hf.bound
  obtain ⟨K₂, hK₂, h₂⟩ := hg.bound
  refine ⟨hf.smooth.add hg.smooth, fun v => add_pos (hf.pos v) (hg.pos v), max K₁ K₂,
    le_max_of_le_left hK₁, fun n hn v => ?_⟩
  have e := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := v)
    (hf.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
  change ‖iteratedFDeriv ℝ n (f + g) v‖ * _ ≤ _
  rw [e]
  have hV : 0 ≤ bracket v ^ n := pow_nonneg (bracket_pos v).le n
  have := hf.pos v; have := hg.pos v
  calc ‖iteratedFDeriv ℝ n f v + iteratedFDeriv ℝ n g v‖ * bracket v ^ n
      ≤ (‖iteratedFDeriv ℝ n f v‖ + ‖iteratedFDeriv ℝ n g v‖) * bracket v ^ n :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) hV
    _ = ‖iteratedFDeriv ℝ n f v‖ * bracket v ^ n + ‖iteratedFDeriv ℝ n g v‖ * bracket v ^ n :=
        add_mul _ _ _
    _ ≤ K₁ * f v + K₂ * g v := add_le_add (h₁ n hn v) (h₂ n hn v)
    _ ≤ max K₁ K₂ * f v + max K₁ K₂ * g v := by gcongr <;> simp
    _ = _ := by ring

/-- Products of weighted symbols. -/
private theorem fourierFree_Sym.mul {f g : Vel → ℝ} (hf : fourierFree_Sym f) (hg : fourierFree_Sym g) :
    fourierFree_Sym fun v => f v * g v := by
  obtain ⟨K₁, hK₁, h₁⟩ := hf.bound
  obtain ⟨K₂, hK₂, h₂⟩ := hg.bound
  refine ⟨hf.smooth.mul hg.smooth, fun v => mul_pos (hf.pos v) (hg.pos v), 64 * K₁ * K₂,
    by positivity, fun n hn v => ?_⟩
  have hfv := hf.pos v; have hgv := hg.pos v
  have hV : 0 ≤ bracket v ^ n := pow_nonneg (bracket_pos v).le n
  refine (mul_le_mul_of_nonneg_right
    (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth v (by exact_mod_cast le_top)) hV).trans ?_
  rw [Finset.sum_mul]
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ *
        ‖iteratedFDeriv ℝ (n - i) g v‖ * bracket v ^ n
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K₁ * f v) * (K₂ * g v) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have e : bracket v ^ n = bracket v ^ i * bracket v ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi']
        rw [e]
        have a1 := h₁ i (hi'.trans hn) v
        have a2 := h₂ (n - i) ((Nat.sub_le n i).trans hn) v
        calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (n - i) g v‖ *
              (bracket v ^ i * bracket v ^ (n - i))
            = (n.choose i : ℝ) * (‖iteratedFDeriv ℝ i f v‖ * bracket v ^ i) *
              (‖iteratedFDeriv ℝ (n - i) g v‖ * bracket v ^ (n - i)) := by ring
          _ ≤ _ := by
            gcongr
            · exact mul_nonneg (norm_nonneg _) (pow_nonneg (bracket_pos v).le _)
    _ = (2 : ℝ) ^ n * (K₁ * K₂) * (f v * g v) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this]; ring
    _ ≤ 64 * K₁ * K₂ * (f v * g v) := by
        have : (2 : ℝ) ^ n ≤ 64 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hn
            _ = 64 := by norm_num
        have : 0 ≤ K₁ * K₂ * (f v * g v) := by positivity
        nlinarith

/-- Composition with a one-variable function, using its rescalings at each point. -/
private theorem fourierFree_Sym.comp {u f : Vel → ℝ} (hu : fourierFree_Sym u) (hf : ContDiff ℝ ∞ f)
    (hfpos : ∀ v, 0 < f v) {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ v₀, ∃ G : ℝ → ℝ, ContDiffOn ℝ ∞ G (Ioi 0) ∧ (∀ v, G ((u v₀)⁻¹ * u v) = f v) ∧
      ∀ i : ℕ, i ≤ 6 → ‖iteratedDeriv i G 1‖ ≤ c * f v₀) : fourierFree_Sym f := by
  obtain ⟨K, hK, hb⟩ := hu.bound
  set K' := max K 1
  have hK1 : 1 ≤ K' := le_max_right _ _
  refine ⟨hf, hfpos, 720 * c * K' ^ 6, by positivity, fun n hn v₀ => ?_⟩
  obtain ⟨G, hGc, hGe, hGb⟩ := hG v₀
  have ht₀ := hu.pos v₀
  have hV := bracket_pos v₀
  set V := bracket v₀
  set D := K' / V
  set ũ : Vel → ℝ := fun v => (u v₀)⁻¹ * u v with hũ
  have hfe : f = G ∘ ũ := funext fun v => (hGe v).symm
  have hũc : ContDiff ℝ ∞ ũ := contDiff_const.mul hu.smooth
  have hũ1 : ũ v₀ = 1 := inv_mul_cancel₀ ht₀.ne'
  have hrange : range ũ ⊆ Ioi 0 := by
    rintro _ ⟨v, rfl⟩; exact mul_pos (inv_pos.mpr ht₀) (hu.pos v)
  have h := norm_iteratedFDeriv_comp_le' (n := n) hrange (uniqueDiffOn_Ioi 0) hGc hũc
    (by exact_mod_cast le_top) v₀ (C := c * f v₀) (D := D) ?_ ?_
  · rw [show iteratedFDeriv ℝ n f v₀ = iteratedFDeriv ℝ n (G ∘ ũ) v₀ by rw [hfe]]
    have hfac : (n ! : ℝ) ≤ 720 := by
      have : n ! ≤ 6 ! := Nat.factorial_le hn
      exact_mod_cast this
    have hDn : D ^ n * V ^ n = K' ^ n := by
      rw [← mul_pow]; congr 1; simp only [D]; field_simp
    have hKn : K' ^ n ≤ K' ^ 6 := pow_le_pow_right₀ hK1 hn
    have := hfpos v₀
    calc ‖iteratedFDeriv ℝ n (G ∘ ũ) v₀‖ * V ^ n ≤ (n ! * (c * f v₀) * D ^ n) * V ^ n :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = n ! * (c * f v₀) * K' ^ n := by rw [mul_assoc _ (D ^ n), hDn]
      _ ≤ 720 * (c * f v₀) * K' ^ 6 := by gcongr
      _ = _ := by ring
  · intro i hi
    rw [hũ1, iteratedFDerivWithin_of_isOpen i isOpen_Ioi (show (1 : ℝ) ∈ Ioi 0 from one_pos),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hGb i (hi.trans hn)
  · intro i hi1 hin
    have e : ũ = (u v₀)⁻¹ • u := rfl
    rw [e, iteratedFDeriv_const_smul_apply (hu.smooth.contDiffAt.of_le
      (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht₀).le]
    have hb' := hb i (hin.trans hn) v₀
    have hVi : 0 < V ^ i := pow_pos hV i
    have h1 : ‖iteratedFDeriv ℝ i u v₀‖ ≤ K * u v₀ / V ^ i := by
      rw [le_div_iff₀ hVi]; exact hb'
    have hKi : K ≤ K' ^ i := (le_max_left K 1).trans (le_self_pow₀ hK1 (by omega))
    calc (u v₀)⁻¹ * ‖iteratedFDeriv ℝ i u v₀‖ ≤ (u v₀)⁻¹ * (K * u v₀ / V ^ i) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr ht₀).le
      _ = K / V ^ i := by field_simp
      _ ≤ K' ^ i / V ^ i := by gcongr
      _ = D ^ i := by rw [div_pow]

/-- Real powers of weighted symbols. -/
private theorem fourierFree_Sym.rpow {u : Vel → ℝ} (hu : fourierFree_Sym u) (p : ℝ) :
    fourierFree_Sym fun v => u v ^ p := by
  set c := ∑ i ∈ Finset.range 7, |(descPochhammer ℝ i).eval p|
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
private theorem fourierFree_iteratedDeriv_log_one (i : ℕ) (hi : 0 < i) (hi6 : i ≤ 6) :
    ‖iteratedDeriv i Real.log 1‖ ≤ 120 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply, Real.deriv_log', iter_deriv_inv]
  simp only [one_zpow, mul_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_natCast]
  have : j ! ≤ 5 ! := Nat.factorial_le (by omega)
  have h6 : (5 ! : ℝ) = 120 := by norm_num [Nat.factorial]
  exact_mod_cast (show (j ! : ℝ) ≤ 120 from h6 ▸ by exact_mod_cast this)

/-- Logarithms of weighted symbols that are at least `e`. -/
private theorem fourierFree_Sym.log {u : Vel → ℝ} (hu : fourierFree_Sym u) (h1 : ∀ v, 1 ≤ Real.log (u v)) :
    fourierFree_Sym fun v => Real.log (u v) := by
  refine hu.comp (hu.smooth.log fun v => (hu.pos v).ne')
    (fun v => zero_lt_one.trans_le (h1 v)) (c := 120) (by norm_num) fun v₀ => ?_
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
      exact (fourierFree_iteratedDeriv_log_one i hi0 hi).trans (by linarith)

/-- `V² = 1 + |v|²`. -/
theorem fourierFree_bracket_sq (v : Vel) : bracket v ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [bracket, Real.sq_sqrt (by positivity)]

/-- `|v| ≤ V`. -/
theorem fourierFree_norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v := by
  rw [bracket]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The base weighted symbol `1 + |v|²`. -/
private theorem fourierFree_sym_q : fourierFree_Sym fun v : Vel => 1 + ‖v‖ ^ 2 := by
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
  have hb2 := fourierFree_bracket_sq v
  have hnb := fourierFree_norm_le_bracket v
  have hbp := bracket_pos v
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (by positivity), pow_zero, mul_one]
    nlinarith
  | 1 =>
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hfd]
    rw [hLv, pow_one]
    nlinarith
  | m + 2 =>
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hfd2]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [norm_iteratedFDeriv_zero]
      have : 0 ≤ bracket v ^ (0 + 2) := by positivity
      calc ‖L‖ * bracket v ^ (0 + 2) ≤ 2 * bracket v ^ (0 + 2) :=
            mul_le_mul_of_nonneg_right hL this
        _ = _ := by rw [zero_add, hb2]
    · rw [iteratedFDeriv_const_of_ne hm.ne', Pi.zero_apply, norm_zero, zero_mul]; positivity

/-! ### The weighted symbols of the datum -/

/-- `V` is a weighted symbol. -/
private theorem fourierFree_sym_bracket : fourierFree_Sym bracket :=
  (fourierFree_sym_q.rpow (1 / 2)).congr fun v => by rw [bracket, Real.sqrt_eq_rpow]

/-- `L(V) = log(e + V)` is a weighted symbol. -/
private theorem fourierFree_sym_log : fourierFree_Sym fun v => Real.log (Real.exp 1 + bracket v) := by
  refine ((fourierFree_sym_const (Real.exp_pos 1)).add fourierFree_sym_bracket).log fun v => ?_
  rw [Real.le_log_iff_exp_le (by have := bracket_pos v; positivity)]
  linarith [bracket_pos v]

/-- `B(V)` is a weighted symbol. -/
private theorem fourierFree_sym_B : fourierFree_Sym B := by
  refine (((fourierFree_sym_bracket.rpow 3).mul (fourierFree_sym_log.rpow (9 / 10))).rpow (-1)).congr
    fun v => ?_
  rw [Real.rpow_neg_one, B, profile]
  norm_num [degree, Kernel.constant, κ]

/-- `D(V)` is a weighted symbol. -/
private theorem fourierFree_sym_D : fourierFree_Sym D := by
  refine ((fourierFree_sym_bracket.rpow (2 / 3)).mul (fourierFree_sym_log.rpow (1 / 24))).congr fun v => ?_
  rw [D, width]
  norm_num [widthExponent, Kernel.constant, κ]

/-- `A(V)` is a weighted symbol. -/
private theorem fourierFree_sym_A : fourierFree_Sym A :=
  ((fourierFree_sym_const one_pos).add (fourierFree_sym_D.mul fourierFree_sym_D)).congr fun _ => by rw [A, sq]

/-- `1/A(V)` is a weighted symbol. -/
private theorem fourierFree_sym_invA : fourierFree_Sym fun v => (A v)⁻¹ :=
  (fourierFree_sym_A.rpow (-1)).congr fun _ => Real.rpow_neg_one _

/-- `B(V) (π/A(V))^{3/2}` is a weighted symbol. -/
private theorem fourierFree_sym_ampFactor : fourierFree_Sym fun v => B v * (π / A v) ^ (3 / 2 : ℝ) :=
  fourierFree_sym_B.mul (((fourierFree_sym_const Real.pi_pos).mul fourierFree_sym_invA).rpow (3 / 2))

/-! ### The Gaussian factor -/

/-- `max(x,1)⁶ e^{-x} ≤ 46081 e^{-x/2}` for `x ≥ 0`. -/
private theorem fourierFree_max_pow_mul_exp_le {x : ℝ} (hx : 0 ≤ x) :
    max x 1 ^ 6 * Real.exp (-x) ≤ 46081 * Real.exp (-(x / 2)) := by
  have h1 : max x 1 ^ 6 ≤ x ^ 6 + 1 := by
    rcases le_total x 1 with h | h
    · rw [max_eq_right h]; norm_num; positivity
    · rw [max_eq_left h]; linarith
  have h2 : x ^ 6 ≤ 46080 * Real.exp (x / 2) := by
    have := Real.pow_div_factorial_le_exp (x := x / 2) (by positivity) 6
    norm_num [Nat.factorial] at this
    nlinarith
  have h3 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by positivity)
  have e : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (-(x / 2))
  have e2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc max x 1 ^ 6 * Real.exp (-x) ≤ (46081 * Real.exp (x / 2)) * Real.exp (-x) := by
        gcongr; linarith
    _ = 46081 * (Real.exp (x / 2) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
        rw [e]; ring
    _ = _ := by rw [e2]; ring

/-- Weighted derivatives of `e^{-λ/A}` through order six, uniformly in `λ ≥ 0`. -/
private theorem fourierFree_gauss_factor_deriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 ≤ lam → ∀ n : ℕ, n ≤ 6 →
    ∀ v : Vel, ‖iteratedFDeriv ℝ n (fun v => Real.exp (-(lam / A v))) v‖ * bracket v ^ n ≤
      C * Real.exp (-(lam / (2 * A v))) := by
  obtain ⟨K, hK, hb⟩ := fourierFree_sym_invA.bound
  set K' := max K 1
  refine ⟨720 * K' ^ 6 * 46081, by positivity, fun lam hlam n hn v => ?_⟩
  have hu := fourierFree_sym_invA.pos v
  have hV := bracket_pos v
  set V := bracket v
  set f : Vel → ℝ := fun w => lam * (A w)⁻¹
  set g : ℝ → ℝ := fun t => Real.exp (-1 * t)
  have hfe : (fun v => Real.exp (-(lam / A v))) = g ∘ f := by
    funext w; simp only [g, f, Function.comp_apply, div_eq_mul_inv]; ring_nf
  set x := lam * (A v)⁻¹
  have hx : 0 ≤ x := by positivity
  set M := K' * max x 1
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  set Dm := M / V
  have hgc : ContDiff ℝ ∞ g := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hfc : ContDiff ℝ ∞ f := contDiff_const.mul fourierFree_sym_invA.smooth
  have h := norm_iteratedFDeriv_comp_le (n := n) hgc hfc (by exact_mod_cast le_top) v
    (C := Real.exp (-x)) (D := Dm) ?_ ?_
  · rw [hfe]
    have hfac : (n ! : ℝ) ≤ 720 := by
      have : n ! ≤ 6 ! := Nat.factorial_le hn
      exact_mod_cast this
    have hDn : Dm ^ n * V ^ n = M ^ n := by
      rw [← mul_pow]; congr 1; simp only [Dm]; field_simp
    have hMn : M ^ n ≤ M ^ 6 := pow_le_pow_right₀ hM hn
    have hmx := fourierFree_max_pow_mul_exp_le hx
    have ex : x / 2 = lam / (2 * A v) := by simp only [x]; field_simp
    rw [ex] at hmx
    calc ‖iteratedFDeriv ℝ n (g ∘ f) v‖ * V ^ n ≤ (n ! * Real.exp (-x) * Dm ^ n) * V ^ n :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = n ! * Real.exp (-x) * M ^ n := by rw [mul_assoc _ (Dm ^ n), hDn]
      _ ≤ 720 * Real.exp (-x) * M ^ 6 := by gcongr
      _ = 720 * K' ^ 6 * (max x 1 ^ 6 * Real.exp (-x)) := by simp only [M]; ring
      _ ≤ 720 * K' ^ 6 * (46081 * Real.exp (-(lam / (2 * A v)))) := by gcongr
      _ = _ := by ring
  · intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simp only [g]
    rw [iteratedDeriv_exp_const_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    simp [f, x]
  · intro i hi1 hin
    have e : f = lam • fun w => (A w)⁻¹ := rfl
    rw [e, iteratedFDeriv_const_smul_apply (fourierFree_sym_invA.smooth.contDiffAt.of_le
      (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg hlam]
    have hVi : 0 < V ^ i := pow_pos hV i
    have h1 : ‖iteratedFDeriv ℝ i (fun w => (A w)⁻¹) v‖ ≤ K * (A v)⁻¹ / V ^ i := by
      rw [le_div_iff₀ hVi]; exact hb i (hin.trans hn) v
    calc lam * ‖iteratedFDeriv ℝ i (fun w => (A w)⁻¹) v‖ ≤ lam * (K * (A v)⁻¹ / V ^ i) :=
          mul_le_mul_of_nonneg_left h1 hlam
      _ = K * x / V ^ i := by simp only [x]; ring
      _ ≤ M / V ^ i := by
          gcongr
          exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hx (by positivity)
      _ ≤ M ^ i / V ^ i := by gcongr; exact le_self_pow₀ hM (by omega)
      _ = Dm ^ i := by rw [div_pow]

/-! ### The amplitude -/

/-- Velocity derivatives of the amplitude through order six gain `V^{-n}`
against the majorant, uniformly in `λ ≥ 0`. -/
theorem fourierFree_amp_deriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 ≤ lam → ∀ n : ℕ, n ≤ 6 →
    ∀ v : Vel, ‖iteratedFDeriv ℝ n (amp lam) v‖ * bracket v ^ n ≤ C * ampMajor lam v := by
  obtain ⟨K₁, hK₁, h₁⟩ := fourierFree_sym_ampFactor.bound
  obtain ⟨K₂, hK₂, h₂⟩ := fourierFree_gauss_factor_deriv_le
  refine ⟨64 * K₁ * K₂ * π ^ (3 / 2 : ℝ), by positivity, fun lam hlam n hn v => ?_⟩
  have hE : ContDiff ℝ ∞ fun v => Real.exp (-(lam / A v)) :=
    Real.contDiff_exp.comp (contDiff_const.div fourierFree_sym_A.smooth fun v => (A_pos v).ne').neg
  have hF := fourierFree_sym_ampFactor.smooth
  have hFv := fourierFree_sym_ampFactor.pos v
  have hAv := A_pos v
  have hV : 0 ≤ bracket v ^ n := pow_nonneg (bracket_pos v).le n
  have e : amp lam = fun v => (B v * (π / A v) ^ (3 / 2 : ℝ)) * Real.exp (-(lam / A v)) := rfl
  rw [e]
  refine (mul_le_mul_of_nonneg_right
    (norm_iteratedFDeriv_mul_le hF hE v (by exact_mod_cast le_top)) hV).trans ?_
  rw [Finset.sum_mul]
  set F := B v * (π / A v) ^ (3 / 2 : ℝ)
  set G := Real.exp (-(lam / (2 * A v)))
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun v => B v * (π / A v) ^ (3 / 2 : ℝ)) v‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun v => Real.exp (-(lam / A v))) v‖ * bracket v ^ n
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K₁ * F) * (K₂ * G) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have e : bracket v ^ n = bracket v ^ i * bracket v ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi']
        rw [e]
        have a1 := h₁ i (hi'.trans hn) v
        have a2 := h₂ lam hlam (n - i) ((Nat.sub_le n i).trans hn) v
        calc (n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun v => B v * (π / A v) ^ (3 / 2 : ℝ)) v‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun v => Real.exp (-(lam / A v))) v‖ *
              (bracket v ^ i * bracket v ^ (n - i))
            = (n.choose i : ℝ) *
              (‖iteratedFDeriv ℝ i (fun v => B v * (π / A v) ^ (3 / 2 : ℝ)) v‖ * bracket v ^ i) *
              (‖iteratedFDeriv ℝ (n - i) (fun v => Real.exp (-(lam / A v))) v‖ *
                bracket v ^ (n - i)) := by ring
          _ ≤ _ := by
            gcongr
            · exact mul_nonneg (norm_nonneg _) (pow_nonneg (bracket_pos v).le _)
    _ = (2 : ℝ) ^ n * (K₁ * K₂) * (F * G) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this]; ring
    _ ≤ 64 * (K₁ * K₂) * (F * G) := by
        have : (2 : ℝ) ^ n ≤ 64 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hn
            _ = 64 := by norm_num
        have : 0 ≤ K₁ * K₂ * (F * G) := by positivity
        nlinarith
    _ = _ := by
        have : F = π ^ (3 / 2 : ℝ) * (B v * A v ^ (-(3 / 2 : ℝ))) := by
          simp only [F]
          rw [Real.div_rpow Real.pi_pos.le hAv.le, Real.rpow_neg hAv.le]; ring
        rw [this]; unfold ampMajor; ring

end BoltzmannBlowup.Torus
