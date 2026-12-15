module

public import BoltzmannBlowup.Torus.Construction.Slab
public import BoltzmannBlowup.Torus.Statement
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The leading spatial singularity: elementary tools

Notation and elementary lemmas for the losses `eq:holder` (1.4) and
`eq:sob` (1.5), proved in §4.5.

* `lossD k = d_k = n_k^{-11/2} L(n_k)^{-67/80}` is the sequence `eq:sequences`
  (4.2), with `L(x) = log(e + x)` (`lossL`).
* `lossChar k x = e^{2πik·x}`, and `lossCoeff h k` is the Fourier
  coefficient of a function of position over the unit cell, so that
  `xCoeff g k v = lossCoeff (g · v) k`.
* `lossFourth g x h` is the centred fourth difference
  `g(x+2h) - 4g(x+h) + 6g(x) - 4g(x-h) + g(x-2h)`. On Fourier coefficients it
  acts as the multiplier `16 sin⁴(πk·h)` (`loss_char_fourth`).
* With the step `h_N = e₀/(8N)` the multiplier is `lossM N k = 16 sin⁴(πk₀/(8N))`.
  It is non-negative, at least `1/16` on the box `N ≤ kᵢ ≤ 2N` and at most
  `(π|k|/(4N))⁴`. Summing the sign `eq:sign` (4.9) against it gives
  `loss_stencil_lower`. The multiplier replaces the smooth multiplier `ψ(k/N)`
  of the paper. The kernel of a finite difference is local, so neither a
  moment condition nor Poisson summation is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The logarithmic weight `L(x) = log(e + x)`. -/
def lossL (x : ℝ) : ℝ := Real.log (Real.exp 1 + x)

/-- The sequence `d_k = n_k^{-11/2} L(n_k)^{-67/80}` of (4.2). -/
def lossD (k : Lattice) : ℝ :=
  bracket (lat k) ^ (-(11 / 2 : ℝ)) * lossL (bracket (lat k)) ^ (-(67 / 80 : ℝ))

/-- The character `e^{2πik·x}`. -/
def lossChar (k : Lattice) (x : Vel) : ℂ :=
  Complex.exp ((2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I)

/-- The Fourier coefficient over the unit cell of a function of position. -/
def lossCoeff (h : Vel → ℝ) (k : Lattice) : ℂ :=
  ∫ x in cell, Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) * h x

/-- The spatial coefficient `xCoeff g k v` is the cell coefficient of `g(·,v)`. -/
theorem loss_xCoeff_eq (g : Vel → Vel → ℝ) (k : Lattice) (v : Vel) :
    xCoeff g k v = lossCoeff (fun x => g x v) k := rfl

/-- The centred fourth difference of `g` at `x` with step `h`. -/
def lossFourth (g : Vel → ℝ) (x h : Vel) : ℝ :=
  g (x + (2 : ℝ) • h) - 4 * g (x + h) + 6 * g x - 4 * g (x - h) + g (x - (2 : ℝ) • h)

/-- The stencil step `h_N = e₀/(8N)`. -/
def lossStep (N : ℕ) : Vel := EuclideanSpace.single 0 (1 / (8 * N : ℝ))

/-- The symbol `16 sin⁴(πk₀/(8N))` of the fourth difference with step `h_N`. -/
def lossM (N : ℕ) (k : Lattice) : ℝ := 16 * Real.sin (Real.pi * k 0 / (8 * N)) ^ 4

/-- The main term `N³ (4N)^{-11/2} L(4N)^{-67/80}` of the lower bound. -/
def lossMain (N : ℕ) : ℝ :=
  (N : ℝ) ^ 3 * (4 * N : ℝ) ^ (-(11 / 2 : ℝ)) * lossL (4 * N) ^ (-(67 / 80 : ℝ))

/-! ### Elementary facts on `L` and `d_k` -/

/-- `L(x) ≥ 1` for `x ≥ 0`. -/
theorem loss_L_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ lossL x := by
  unfold lossL
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

/-- `L` is monotone on `[0,∞)`. -/
theorem loss_L_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : lossL x ≤ lossL y := by
  unfold lossL
  exact Real.log_le_log (by positivity) (by linarith)

private theorem loss_L_le {x : ℝ} (hx : 0 ≤ x) : lossL x ≤ Real.exp 1 + x := by
  unfold lossL
  have := Real.log_le_sub_one_of_pos (show 0 < Real.exp 1 + x by positivity)
  linarith

private theorem loss_bracket_pos (v : Vel) : 0 < bracket v := by
  unfold bracket; positivity

private theorem loss_bracket_sq (v : Vel) : bracket v ^ 2 = 1 + ‖v‖ ^ 2 := by
  unfold bracket; rw [Real.sq_sqrt (by positivity)]

private theorem loss_d_pos (k : Lattice) : 0 < lossD k := by
  unfold lossD
  have h1 := loss_bracket_pos (lat k)
  have h2 := loss_L_ge_one h1.le
  positivity

private theorem loss_d_nonneg (k : Lattice) : 0 ≤ lossD k := (loss_d_pos k).le

/-- `d_k ≤ (1 + |k|²)^{-11/4}`. -/
private theorem loss_d_le (k : Lattice) : lossD k ≤ (1 + ‖lat k‖ ^ 2) ^ (-(11 / 4 : ℝ)) := by
  unfold lossD
  have h1 := loss_bracket_pos (lat k)
  have h2 := loss_L_ge_one h1.le
  have hL : lossL (bracket (lat k)) ^ (-(67 / 80 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h2 (by norm_num)
  have hb : bracket (lat k) ^ (-(11 / 2 : ℝ)) = (1 + ‖lat k‖ ^ 2) ^ (-(11 / 4 : ℝ)) := by
    unfold bracket
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hb]
  calc _ ≤ (1 + ‖lat k‖ ^ 2) ^ (-(11 / 4 : ℝ)) * 1 := by gcongr
    _ = _ := mul_one _

/-- `d_k` is bounded below in terms of an upper bound on `n_k`. -/
private theorem loss_d_ge {k : Lattice} {X : ℝ} (hX : bracket (lat k) ≤ X) :
    X ^ (-(11 / 2 : ℝ)) * lossL X ^ (-(67 / 80 : ℝ)) ≤ lossD k := by
  unfold lossD
  have h1 := loss_bracket_pos (lat k)
  have hL1 := loss_L_ge_one h1.le
  have hX0 : 0 < X := lt_of_lt_of_le h1 hX
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos h1 hX (by norm_num))
    (Real.rpow_le_rpow_of_nonpos (by linarith) (loss_L_mono h1.le hX) (by norm_num))
    (Real.rpow_nonneg (by linarith [loss_L_ge_one hX0.le]) _) (Real.rpow_nonneg h1.le _)

/-! ### Lattice sums -/

private theorem loss_lat_apply (k : Lattice) (i : Fin 3) : (lat k) i = (k i : ℝ) := lat_apply k i

/-- `|k|² = ∑ᵢ kᵢ²`. -/
theorem loss_norm_lat_sq (k : Lattice) : ‖lat k‖ ^ 2 = ∑ i, ((k i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [lat_apply]

/-- `|kᵢ| ≤ |k|`. -/
theorem loss_abs_le_norm_lat (k : Lattice) (i : Fin 3) : |(k i : ℝ)| ≤ ‖lat k‖ := by
  have := PiLp.norm_apply_le (lat k) i
  rw [Real.norm_eq_abs] at this
  simpa [lat_apply] using this

/-- Finite sums of products over `ℤ³` are bounded by the cube of a uniform
bound on one-dimensional finite sums. -/
private lemma loss_sum_prod_le (g : ℤ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (M : ℝ)
    (hM : ∀ (t : Finset ℤ), ∑ n ∈ t, g n ≤ M) (u : Finset Lattice) :
    ∑ k ∈ u, ∏ i, g (k i) ≤ M ^ 3 := by
  classical
  set t : Fin 3 → Finset ℤ := fun i => u.image (fun k => k i)
  have hsub : u ⊆ Fintype.piFinset t := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ hk
  calc ∑ k ∈ u, ∏ i, g (k i)
      ≤ ∑ k ∈ Fintype.piFinset t, ∏ i, g (k i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => Finset.prod_nonneg fun i _ => hg0 (k i))
    _ = ∏ i, ∑ n ∈ t i, g n := (Finset.prod_univ_sum t (fun _ => g)).symm
    _ ≤ ∏ _i : Fin 3, M :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => hg0 n)
          (fun i _ => hM (t i))
    _ = M ^ 3 := by simp

/-- One-dimensional summability of `(1 + n²)^{-q}` for `q > 1/2`. -/
private lemma loss_summable_one {q : ℝ} (hq : 1 / 2 < q) :
    Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-q)) := by
  refine Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow (b := 2 * q)
    (by linarith)) ?_
  have : {n : ℤ | n = 0}.Finite := Set.finite_singleton 0
  filter_upwards [this.compl_mem_cofinite] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hpos : 0 < |(n : ℝ)| := abs_pos.mpr hn0
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : |(n : ℝ)| ^ (-(2 * q)) = (|(n : ℝ)| ^ 2) ^ (-q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; ring_nf
  rw [h1, sq_abs]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- Summability of `(1 + |k|²)^{-p}` over `ℤ³` for `p > 3/2`. -/
theorem loss_summable {p : ℝ} (hp : 3 / 2 < p) :
    Summable (fun k : Lattice => (1 + ‖lat k‖ ^ 2) ^ (-p)) := by
  have hs := loss_summable_one (q := p / 3) (by linarith)
  have hle : ∀ k : Lattice, (1 + ‖lat k‖ ^ 2) ^ (-p) ≤
      ∏ i, (1 + ((k i : ℤ) : ℝ) ^ 2) ^ (-(p / 3)) := by
    intro k
    have hsplit : (1 + ‖lat k‖ ^ 2) ^ (-p) = ∏ _i : Fin 3, (1 + ‖lat k‖ ^ 2) ^ (-(p / 3)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_mul_natCast (by positivity)]
      congr 1; push_cast; ring
    rw [hsplit]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have := loss_abs_le_norm_lat k i
    have h2 : ((k i : ℤ) : ℝ) ^ 2 ≤ ‖lat k‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    linarith
  refine summable_of_sum_le (c := (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (-(p / 3))) ^ 3)
    (fun k => by positivity) fun u => ?_
  refine (Finset.sum_le_sum fun k _ => hle k).trans ?_
  exact loss_sum_prod_le (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-(p / 3))) (fun n => by positivity)
    _ (fun t => hs.sum_le_tsum t (fun _ _ => by positivity)) u

/-- The sequence `d_k` is summable over `ℤ³`. -/
theorem loss_d_summable : Summable lossD :=
  (loss_summable (p := 11 / 4) (by norm_num)).of_nonneg_of_le loss_d_nonneg loss_d_le

/-! ### The fourth difference on characters -/

private theorem loss_char_add (k : Lattice) (x y : Vel) :
    lossChar k (x + y) = lossChar k x * lossChar k y := by
  unfold lossChar
  rw [← Complex.exp_add, inner_add_right]
  congr 1; push_cast; ring

/-- `e^{2πik·(-x)} = e^{-2πik·x}`. -/
theorem loss_char_neg (k : Lattice) (x : Vel) :
    lossChar k (-x) = Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) := by
  unfold lossChar
  rw [inner_neg_right]
  congr 1; push_cast; ring

/-- The characters have modulus one. -/
theorem loss_norm_char (k : Lattice) (x : Vel) : ‖lossChar k x‖ = 1 := by
  unfold lossChar
  exact Complex.norm_exp_ofReal_mul_I _

private theorem loss_char_smul (k : Lattice) (c : ℝ) (h : Vel) :
    lossChar k (c • h) =
      Complex.exp (((2 * c * (Real.pi * ⟪lat k, h⟫)) : ℝ) * Complex.I) := by
  unfold lossChar
  rw [inner_smul_right, show 2 * Real.pi * (c * ⟪lat k, h⟫) =
    2 * c * (Real.pi * ⟪lat k, h⟫) by ring]

/-- The fourth difference of a character is the character times `16 sin⁴(πk·h)`. -/
theorem loss_char_fourth (k : Lattice) (x h : Vel) :
    lossChar k (x + (2 : ℝ) • h) - 4 * lossChar k (x + h) + 6 * lossChar k x
      - 4 * lossChar k (x - h) + lossChar k (x - (2 : ℝ) • h) =
      lossChar k x * ((16 * Real.sin (Real.pi * ⟪lat k, h⟫) ^ 4 : ℝ) : ℂ) := by
  set θ : ℝ := Real.pi * ⟪lat k, h⟫
  have e1 : x + h = x + (1 : ℝ) • h := by simp
  have e2 : x - h = x + (-1 : ℝ) • h := by simp [sub_eq_add_neg]
  have e3 : x - (2 : ℝ) • h = x + (-2 : ℝ) • h := by simp [sub_eq_add_neg]
  rw [e1, e2, e3, loss_char_add, loss_char_add, loss_char_add, loss_char_add,
    loss_char_smul, loss_char_smul, loss_char_smul, loss_char_smul]
  set z := Complex.exp ((θ : ℂ) * Complex.I)
  set w := Complex.exp (-(θ : ℂ) * Complex.I)
  have hzw : z * w = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have p4 : Complex.exp (((2 * 2 * θ : ℝ)) * Complex.I) = z ^ 4 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have p2 : Complex.exp (((2 * 1 * θ : ℝ)) * Complex.I) = z ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have m2 : Complex.exp (((2 * (-1) * θ : ℝ)) * Complex.I) = w ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have m4 : Complex.exp (((2 * (-2) * θ : ℝ)) * Complex.I) = w ^ 4 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hs : Complex.sin (θ : ℂ) = (w - z) * Complex.I / 2 := by
    rw [Complex.sin]
  rw [p4, p2, m2, m4]
  push_cast
  rw [hs]
  have hI : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; simp
  set c := lossChar k x
  linear_combination (-(c * (-4 * w ^ 2 + 6 * (w * z + 1) - 4 * z ^ 2))) * hzw
    - (c * (w - z) ^ 4) * hI

/-! ### The stencil multiplier -/

/-- The symbol of the fourth difference is non-negative. -/
theorem loss_m_nonneg (N : ℕ) (k : Lattice) : 0 ≤ lossM N k := by
  unfold lossM
  have : Real.sin (Real.pi * k 0 / (8 * N)) ^ 4 = (Real.sin (Real.pi * k 0 / (8 * N)) ^ 2) ^ 2 := by
    ring
  rw [this]; positivity

/-- The symbol of the fourth difference is at most `16`. -/
theorem loss_m_le (N : ℕ) (k : Lattice) : lossM N k ≤ 16 := by
  unfold lossM
  set y := Real.pi * k 0 / (8 * N)
  have h1 := Real.sin_sq_le_one y
  have : Real.sin y ^ 4 = (Real.sin y ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (Real.sin y)]

/-- At low frequency the symbol is small: `16 sin⁴(πk₀/(8N)) ≤ (π|k|/(4N))⁴`. -/
theorem loss_m_le_low (N : ℕ) (k : Lattice) :
    lossM N k ≤ (Real.pi * ‖lat k‖ / (4 * N)) ^ 4 := by
  unfold lossM
  set y := Real.pi * k 0 / (8 * N)
  have hy : |y| ≤ Real.pi * ‖lat k‖ / (8 * N) := by
    simp only [y, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8), Nat.abs_cast]
    gcongr
    exact loss_abs_le_norm_lat k 0
  have h1 : Real.sin y ^ 4 ≤ (Real.pi * ‖lat k‖ / (8 * N)) ^ 4 := by
    rw [← Even.pow_abs (by decide : Even 4) (Real.sin y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans hy) 4
  calc 16 * Real.sin y ^ 4 ≤ 16 * (Real.pi * ‖lat k‖ / (8 * N)) ^ 4 := by linarith
    _ = (Real.pi * ‖lat k‖ / (4 * N)) ^ 4 := by ring

/-- On the box `N ≤ k₀ ≤ 2N` the symbol is at least `1/16`. -/
private theorem loss_m_ge (N : ℕ) (hN : 1 ≤ N) (k : Lattice) (h1 : (N : ℤ) ≤ k 0) (h2 : k 0 ≤ 2 * N) :
    1 / 16 ≤ lossM N k := by
  unfold lossM
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1r : (N : ℝ) ≤ k 0 := by exact_mod_cast h1
  have h2r : (k 0 : ℝ) ≤ 2 * N := by exact_mod_cast h2
  set y := Real.pi * k 0 / (8 * N)
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by positivity)
  have hy1 : y ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hs := Real.mul_le_sin hy0 hy1
  have hq : 2 / Real.pi * y = k 0 / (4 * N) := by
    simp only [y]; field_simp; ring
  have hq' : (1 : ℝ) / 4 ≤ k 0 / (4 * N) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hs' : 1 / 4 ≤ Real.sin y := by linarith
  have : (1 / 4 : ℝ) ^ 4 ≤ Real.sin y ^ 4 := pow_le_pow_left₀ (by norm_num) hs' 4
  linarith

/-! ### Summation of the sign against the stencil multiplier -/

/-- The box `N ≤ kᵢ ≤ 2N` of frequencies carrying the main term. -/
private def loss_box (N : ℕ) : Finset Lattice :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (N : ℤ) (2 * N))

private theorem loss_box_card (N : ℕ) : (loss_box N).card = (N + 1) ^ 3 := by
  unfold loss_box
  rw [Fintype.card_piFinset, Int.card_Icc]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private theorem loss_box_norm {N : ℕ} (hN : 1 ≤ N) {k : Lattice} (hk : k ∈ loss_box N) :
    (N : ℝ) ≤ ‖lat k‖ ∧ ‖lat k‖ ≤ 4 * N ∧ bracket (lat k) ≤ 4 * N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmem : ∀ i, (N : ℝ) ≤ k i ∧ (k i : ℝ) ≤ 2 * N := by
    intro i
    have := Fintype.mem_piFinset.mp hk i
    rw [Finset.mem_Icc] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hsq := loss_norm_lat_sq k
  simp only [Fin.sum_univ_three] at hsq
  have h0 := hmem 0; have h1 := hmem 1; have h2 := hmem 2
  have hup : ‖lat k‖ ^ 2 ≤ 12 * (N : ℝ) ^ 2 := by rw [hsq]; nlinarith
  have hlo : (N : ℝ) ^ 2 ≤ ‖lat k‖ ^ 2 := by rw [hsq]; nlinarith
  have hn := norm_nonneg (lat k)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  unfold bracket
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-- Lower bound for `main(N)`: `main(N) ≥ 1/(14336 N³ √N)`. -/
theorem loss_main_ge {N : ℕ} (hN : 1 ≤ N) :
    1 / (14336 * (N : ℝ) ^ 3 * Real.sqrt N) ≤ lossMain N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  unfold lossMain
  have hL1 : 1 ≤ lossL (4 * N) := loss_L_ge_one (by positivity)
  have hL : lossL (4 * N) ≤ 7 * N := by
    have := loss_L_le (show (0 : ℝ) ≤ 4 * N by positivity)
    have := Real.exp_one_lt_three; linarith
  have h1 : lossL (4 * N) ^ (-1 : ℝ) ≤ lossL (4 * N) ^ (-(67 / 80 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : (1 : ℝ) / (7 * N) ≤ (lossL (4 * N))⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by linarith) hL
  have h3 : (4 * N : ℝ) ^ (-(11 / 2 : ℝ)) = 1 / (2048 * (N : ℝ) ^ 5 * Real.sqrt N) := by
    rw [Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hN0.le,
      show (11 / 2 : ℝ) = (5 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_add hN0, Real.rpow_natCast, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp
    norm_num
  rw [h3]
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  calc 1 / (14336 * (N : ℝ) ^ 3 * Real.sqrt N)
      = (N : ℝ) ^ 3 * (1 / (2048 * (N : ℝ) ^ 5 * Real.sqrt N)) * (1 / (7 * N)) := by
        field_simp; ring
    _ ≤ _ := by gcongr; exact h2.trans h1

/-- Summing the sign (4.9) against the stencil multiplier: if the moving-frame
coefficients `a k` are bounded by `C d_k` and have real part at most `-c d_k`
for `K₀ ≤ |k| ≤ 4N²`, then for `N` large the weighted sum is at most
`-(c/32) main(N)`. The box gives the main term, frequencies below `K₀` cost
`O(N⁻⁴)` since the symbol is `O((|k|/N)⁴)`, and frequencies above `4N²`
cost `O(N⁻⁴)` by the decay of `d_k`. -/
theorem loss_stencil_lower {C c K₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → ∀ a : Lattice → ℂ, (∀ k, ‖a k‖ ≤ C * lossD k) →
      (∀ k, K₀ ≤ ‖lat k‖ → ‖lat k‖ ≤ 4 * (N : ℝ) ^ 2 → (a k).re ≤ -(c * lossD k)) →
      ∑' k, lossM N k * (a k).re ≤ -(c / 32 * lossMain N) := by
  classical
  set S₁ := ∑' k, lossD k
  have hS₁ : 0 ≤ S₁ := tsum_nonneg loss_d_nonneg
  have hsum₂ := loss_summable (p := 13 / 8) (by norm_num)
  set S₂ := ∑' k : Lattice, (1 + ‖lat k‖ ^ 2) ^ (-(13 / 8 : ℝ))
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun _ => by positivity
  set K := max K₀ 0
  set E := C * S₁ * Real.pi ^ 4 * K ^ 4 / 256 + C * S₂
  have hE : 0 ≤ E := by positivity
  set T := 32 * 14336 * E / c
  refine ⟨max ⌈T ^ 2⌉₊ ⌈K⌉₊ + 1, by omega, fun N hN a ha hsign => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hNK : K ≤ N := by
    have : ⌈K⌉₊ ≤ N := by omega
    exact (Nat.le_ceil K).trans (by exact_mod_cast this)
  have hNT : T ^ 2 ≤ N := by
    have : ⌈T ^ 2⌉₊ ≤ N := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  -- the comparison family
  set β₁ : Lattice → ℝ := fun k => if k ∈ loss_box N then -(c / 16 * lossD k) else 0
  set ε := C * (Real.pi * K / (4 * N)) ^ 4
  set β₃ : Lattice → ℝ := fun k => if 4 * (N : ℝ) ^ 2 < ‖lat k‖ then 16 * C * lossD k else 0
  have hb : ∀ k, ‖lossM N k * (a k).re‖ ≤ 16 * C * lossD k := by
    intro k
    rw [norm_mul, Real.norm_of_nonneg (loss_m_nonneg N k), mul_assoc]
    exact mul_le_mul (loss_m_le N k) ((Complex.abs_re_le_norm _).trans (ha k)) (norm_nonneg _)
      (by norm_num)
  have hbs : Summable (fun k => lossM N k * (a k).re) :=
    Summable.of_norm_bounded (loss_d_summable.mul_left (16 * C)) hb
  have hs₁ : Summable β₁ := summable_of_ne_finset_zero (s := loss_box N) fun k hk => by
    simp [β₁, hk]
  have hs₂ : Summable (fun k => ε * lossD k) := loss_d_summable.mul_left ε
  have hβ₃le : ∀ k, β₃ k ≤ 16 * C / (16 * (N : ℝ) ^ 4) *
      (1 + ‖lat k‖ ^ 2) ^ (-(13 / 8 : ℝ)) := by
    intro k
    simp only [β₃]
    split_ifs with hk
    · have hx : 16 * (N : ℝ) ^ 4 ≤ 1 + ‖lat k‖ ^ 2 := by
        have : (4 * (N : ℝ) ^ 2) ^ 2 ≤ ‖lat k‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hk.le 2
        nlinarith
      have h1 : (1 : ℝ) ≤ 1 + ‖lat k‖ ^ 2 := by nlinarith [sq_nonneg ‖lat k‖]
      have hd := loss_d_le k
      have hsplit : (1 + ‖lat k‖ ^ 2) ^ (-(11 / 4 : ℝ)) =
          (1 + ‖lat k‖ ^ 2) ^ (-(13 / 8 : ℝ)) * (1 + ‖lat k‖ ^ 2) ^ (-(9 / 8 : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have h9 : (1 + ‖lat k‖ ^ 2) ^ (-(9 / 8 : ℝ)) ≤ 1 / (16 * (N : ℝ) ^ 4) := by
        calc (1 + ‖lat k‖ ^ 2) ^ (-(9 / 8 : ℝ)) ≤ (1 + ‖lat k‖ ^ 2) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
          _ = 1 / (1 + ‖lat k‖ ^ 2) := by rw [Real.rpow_neg_one, one_div]
          _ ≤ 1 / (16 * (N : ℝ) ^ 4) := one_div_le_one_div_of_le (by positivity) hx
      calc 16 * C * lossD k ≤ 16 * C * (1 + ‖lat k‖ ^ 2) ^ (-(11 / 4 : ℝ)) := by gcongr
        _ = 16 * C * ((1 + ‖lat k‖ ^ 2) ^ (-(13 / 8 : ℝ)) *
            (1 + ‖lat k‖ ^ 2) ^ (-(9 / 8 : ℝ))) := by rw [hsplit]
        _ ≤ 16 * C * ((1 + ‖lat k‖ ^ 2) ^ (-(13 / 8 : ℝ)) * (1 / (16 * (N : ℝ) ^ 4))) := by
            gcongr
        _ = _ := by ring
    · positivity
  have hs₃ : Summable β₃ := by
    refine Summable.of_nonneg_of_le (fun k => ?_) hβ₃le (hsum₂.mul_left _)
    simp only [β₃]; split_ifs <;> [exact mul_nonneg (by positivity) (loss_d_nonneg k); rfl]
  -- pointwise comparison
  have hpt : ∀ k, lossM N k * (a k).re ≤ β₁ k + ε * lossD k + β₃ k := by
    intro k
    have hm0 := loss_m_nonneg N k
    have hlow0 : 0 ≤ ε * lossD k := mul_nonneg (by positivity) (loss_d_nonneg k)
    have hβ₃0 : 0 ≤ β₃ k := by
      simp only [β₃]; split_ifs <;> [exact mul_nonneg (by positivity) (loss_d_nonneg k); rfl]
    by_cases hbox : k ∈ loss_box N
    · obtain ⟨hn1, hn2, -⟩ := loss_box_norm hN1 hbox
      have hK0 : K₀ ≤ ‖lat k‖ := (le_max_left K₀ 0).trans (hNK.trans hn1)
      have hre := hsign k hK0 (hn2.trans (by nlinarith))
      have hk0 : (N : ℤ) ≤ k 0 ∧ k 0 ≤ 2 * N := by
        have := Fintype.mem_piFinset.mp hbox 0
        rwa [Finset.mem_Icc] at this
      have hm := loss_m_ge N hN1 k hk0.1 hk0.2
      have hd := loss_d_nonneg k
      have : lossM N k * (a k).re ≤ 1 / 16 * (a k).re := by
        have : (a k).re ≤ 0 := hre.trans (by nlinarith)
        nlinarith
      simp only [β₁, hbox, ↓reduceIte]
      nlinarith
    · simp only [β₁, hbox, ↓reduceIte, zero_add]
      by_cases hlo : ‖lat k‖ < K₀
      · have hK : ‖lat k‖ ≤ K := hlo.le.trans (le_max_left _ _)
        have hm : lossM N k ≤ (Real.pi * K / (4 * N)) ^ 4 :=
          (loss_m_le_low N k).trans (by gcongr)
        have := (Complex.re_le_norm (a k)).trans (ha k)
        have h' : lossM N k * (a k).re ≤ (Real.pi * K / (4 * N)) ^ 4 * (C * lossD k) := by
          calc lossM N k * (a k).re ≤ lossM N k * (C * lossD k) :=
                mul_le_mul_of_nonneg_left this hm0
            _ ≤ _ := mul_le_mul_of_nonneg_right hm (mul_nonneg hC (loss_d_nonneg k))
        have : (Real.pi * K / (4 * N)) ^ 4 * (C * lossD k) = ε * lossD k := by ring
        linarith
      · replace hlo := not_lt.mp hlo
        by_cases hhi : 4 * (N : ℝ) ^ 2 < ‖lat k‖
        · have h' := (Real.le_norm_self _).trans (hb k)
          simp only [β₃, hhi, ↓reduceIte]
          linarith
        · replace hhi := not_lt.mp hhi
          have hre := hsign k hlo hhi
          have : (a k).re ≤ 0 := hre.trans (by nlinarith [loss_d_nonneg k])
          have : lossM N k * (a k).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0 this
          linarith
  -- sum the comparison
  have hsum := hbs.tsum_le_tsum hpt ((hs₁.add hs₂).add hs₃)
  rw [(hs₁.add hs₂).tsum_add hs₃, hs₁.tsum_add hs₂, tsum_mul_left] at hsum
  have h1 : ∑' k, β₁ k = -(c / 16 * ∑ k ∈ loss_box N, lossD k) := by
    rw [tsum_eq_sum (s := loss_box N) (fun k hk => by simp [β₁, hk])]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk => by simp [β₁, hk]
  have h3 : ∑' k, β₃ k ≤ 16 * C / (16 * (N : ℝ) ^ 4) * S₂ := by
    rw [← tsum_mul_left]
    exact hs₃.tsum_le_tsum hβ₃le (hsum₂.mul_left _)
  -- the box sum
  have hbox : lossMain N ≤ ∑ k ∈ loss_box N, lossD k := by
    have hlow : ∀ k ∈ loss_box N, (4 * N : ℝ) ^ (-(11 / 2 : ℝ)) *
        lossL (4 * N) ^ (-(67 / 80 : ℝ)) ≤ lossD k :=
      fun k hk => loss_d_ge (loss_box_norm hN1 hk).2.2
    have := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [loss_box_card, nsmul_eq_mul] at this
    refine le_trans ?_ this
    unfold lossMain
    rw [mul_assoc]
    have hpos : 0 ≤ (4 * N : ℝ) ^ (-(11 / 2 : ℝ)) * lossL (4 * N) ^ (-(67 / 80 : ℝ)) := by
      have := loss_L_ge_one (show (0 : ℝ) ≤ 4 * N by positivity)
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by linarith) _)
    refine mul_le_mul_of_nonneg_right ?_ hpos
    push_cast
    nlinarith
  -- the error terms
  have hmain := loss_main_ge hN1
  have hsq : T ≤ Real.sqrt N := by
    rcases le_or_gt T 0 with hT | hT
    · exact hT.trans (Real.sqrt_nonneg _)
    · exact Real.le_sqrt_of_sq_le hNT
  have herr : ε * S₁ + 16 * C / (16 * (N : ℝ) ^ 4) * S₂ ≤ c / 32 * lossMain N := by
    have hε : ε * S₁ + 16 * C / (16 * (N : ℝ) ^ 4) * S₂ = E / (N : ℝ) ^ 4 := by
      simp only [ε, E]; field_simp; ring
    rw [hε]
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
    have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain (by positivity))
    rw [div_le_iff₀ (by positivity)]
    have hTE : 32 * 14336 * E ≤ c * Real.sqrt N := by
      have := mul_le_mul_of_nonneg_left hsq hc.le
      simp only [T] at this
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have : c / 32 * (1 / (14336 * (N : ℝ) ^ 3 * Real.sqrt N)) * (N : ℝ) ^ 4 =
        c * Real.sqrt N / (32 * 14336) := by
      field_simp
      nlinarith [hsN]
    rw [this, le_div_iff₀ (by norm_num)]
    linarith
  rw [h1] at hsum
  nlinarith

end BoltzmannBlowup.Torus
