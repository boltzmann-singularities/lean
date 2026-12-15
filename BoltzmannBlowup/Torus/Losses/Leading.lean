module

public import BoltzmannBlowup.Torus.Losses.FourierSeries

/-!
# The leading spatial singularity

This file proves the losses `eq:holder` (1.4) and `eq:sob` (1.5) for the slab
solution `slabSol d` from five inputs of the earlier sections (§4.5,
`slab_losses_of`). The inputs are stated as `LossGapSmooth`,
`LossGapContinuous`, `LossGapCoeff`, `LossGapC2` and `LossGapSign`: `C⁸`
phase regularity before the focus (`sec:reg`), continuity (§2), the
coefficient bound `|f_k(t,v)| ≲ d_k` and the `C²` endpoint (§4.4), and the
sign `eq:sign` (4.9) of the leading coefficient. The structure `LossInputs`
collects them.

From the sign we localise with the centred fourth difference of step
`h_N = e₀/(8N)` in place of the smooth multiplier `ψ(k/N)` of the paper. Its
Fourier symbol `16 sin⁴(πk₀/(8N))` is non-negative. Summing the sign over
`K₀ ≤ |k| ≤ 4N²` therefore gives `-Δ⁴f ≥ c main(N)` with
`main(N) = N³(4N)^{-11/2}L(4N)^{-67/80} ≍ N^{-5/2}L(N)^{-67/80}`
(`loss_stencil_lower`). The fourth difference is local, so

* at `v = 0` it is at most `32 ‖f‖_{C^{2,α}(U)} |h|^{2+α}`, which gives
  `‖f(t,·,0)‖_{C^{2,α}(U)} ≳ N^{2+α} main(N) ≍ N^{α-1/2}L(N)^{-67/80}`;
* for small `|v|` it does not see the cutoff `χ`. Cauchy–Schwarz gives
  `‖χf(t,·,v)‖²_{H^s} ≳ main(N)² N^{2a}` with `a = (s+1)/2` for `4 < s ≤ 5`,
  and larger `s` follow by monotonicity in `s`.

These are the rates `eq:rate` (4.10). For `t < 1` they hold once
`1 - t ≲ N^{-5}`, and at `t = 1` for all large `N`. This gives the limits and
the infinite values at the focusing time. Finiteness before the focus follows
from the `C⁸` regularity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Inputs from the earlier sections -/

/-- Input (from §3, `slab_phase_smooth`): before the focusing time the slab
solution is `C⁸` in all phase variables. -/
def LossGapSmooth : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ 8 (fun z : Vel × Vel => slabSol d t z.1 z.2)

/-- Input (from §2, `slab_continuity`): the slab solution is continuous on
`[0,2] × 𝕋³ × ℝ³`. -/
def LossGapContinuous : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)

/-- Input (from §4.4): velocity Fourier inversion of (4.3) gives
`|f_k(t,v)| ≲ d_k` uniformly in `t ∈ [0,2]` and `v`. -/
def LossGapCoeff : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ (k : Lattice) (v : Vel),
      ‖xCoeff (slabSol d t) k v‖ ≤ C * lossD k

/-- Input (from §4.4, the Hölder endpoint): `f(t,·,v)` is `C²` in position for
`0 ≤ t ≤ 2`, since `∑ |k|² d_k < ∞`. -/
def LossGapC2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ v : Vel, ContDiff ℝ 2 (fun x => slabSol d t x v)

/-- Input (§4.5, (4.7)–(4.9)): the sign of the leading coefficient. There are
`c₀, c₁ > 0` and `K₀` such that, in the moving frame,
`Re(e^{-iτK_k·v} f_k(t,v)) ≤ -c₁ ε² d_k` whenever `|k| ≥ K₀`, `|v| ≤ 1` and
`0 ≤ τ = 1 - t ≤ c₀ |k|^{-5/2} L(|k|)^{1/16}` (this is (4.9) with `N = |k|`). -/
def LossGapSign : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    ∃ c₀ c₁ K₀ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Lattice, K₀ ≤ ‖lat k‖ →
      1 - t ≤ c₀ * ‖lat k‖ ^ (-(5 / 2 : ℝ)) * lossL ‖lat k‖ ^ (1 / 16 : ℝ) →
      ∀ v : Vel, ‖v‖ ≤ 1 →
        (Complex.exp (-(2 * Real.pi * ((1 - t) * ⟪lat k, v⟫) : ℝ) * Complex.I) *
          xCoeff (slabSol d t) k v).re ≤ -(c₁ * d ^ 2 * lossD k)

/-! ### Collected inputs -/

/-- The inputs of §4.5 for the amplitude `d`. -/
structure LossInputs (d : ℝ) : Prop where
  /-- Joint measurability. -/
  borel : BorelGas (slabSol d)
  /-- Periodicity in position. -/
  periodic : Periodic (slabSol d)
  /-- `C⁸` before the focus. -/
  smooth : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ 8 (fun z : Vel × Vel => slabSol d t z.1 z.2)
  /-- Continuity on the slab. -/
  cont : ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)
  /-- The coefficient bound. -/
  coeff : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ (k : Lattice) (v : Vel),
      ‖xCoeff (slabSol d t) k v‖ ≤ C * lossD k
  /-- `C²` in position. -/
  c2 : ∀ t ∈ Icc (0 : ℝ) 2, ∀ v : Vel, ContDiff ℝ 2 (fun x => slabSol d t x v)
  /-- The sign (4.9). -/
  sign : ∃ c₀ c₁ K₀ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Lattice, K₀ ≤ ‖lat k‖ →
      1 - t ≤ c₀ * ‖lat k‖ ^ (-(5 / 2 : ℝ)) * lossL ‖lat k‖ ^ (1 / 16 : ℝ) →
      ∀ v : Vel, ‖v‖ ≤ 1 →
        (Complex.exp (-(2 * Real.pi * ((1 - t) * ⟪lat k, v⟫) : ℝ) * Complex.I) *
          xCoeff (slabSol d t) k v).re ≤ -(c₁ * d ^ 2 * lossD k)

/-- The five inputs give `LossInputs d` for all small amplitudes `d`. -/
theorem loss_inputs_exists (h_smooth : LossGapSmooth)
    (h_continuous : LossGapContinuous) (h_coeff : LossGapCoeff) (h_C2 : LossGapC2)
    (h_sign : LossGapSign) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    LossInputs d := by
  obtain ⟨e1, he1, he1', h1⟩ := h_smooth
  obtain ⟨e2, he2, -, h2⟩ := h_continuous
  obtain ⟨e3, he3, -, h3⟩ := h_coeff
  obtain ⟨e4, he4, -, h4⟩ := h_C2
  obtain ⟨e5, he5, -, h5⟩ := h_sign
  refine ⟨min e1 (min e2 (min e3 (min e4 e5))), by positivity,
    (min_le_left _ _).trans he1', fun d hd hds => ?_⟩
  have hd1 : d ≤ e1 := hds.trans (min_le_left _ _)
  have hd2 : d ≤ e2 := hds.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : d ≤ e3 := hds.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hd4 : d ≤ e4 := hds.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hd5 : d ≤ e5 := hds.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hb, -, -, hper, -⟩ := slabSol_spec hd (hd1.trans he1')
  exact ⟨hb, hper, h1 d hd hd1, h2 d hd hd2, h3 d hd hd3, h4 d hd hd4, h5 d hd hd5⟩

/-! ### The fourth difference on the Fourier side -/

private theorem loss_inner_step (k : Lattice) (N : ℕ) :
    Real.pi * ⟪lat k, lossStep N⟫ = Real.pi * k 0 / (8 * N) := by
  simp [lossStep, EuclideanSpace.inner_single_right, lat_apply]
  ring

private theorem loss_norm_step (N : ℕ) : ‖lossStep N‖ = 1 / (8 * N) := by
  simp [lossStep]

private theorem loss_char_zero (k : Lattice) : lossChar k 0 = 1 := by
  simp [lossChar]

/-- The fourth difference of a continuous periodic function with summable
coefficients, as a sum over frequencies against the symbol `lossM`. -/
private theorem loss_fourth_eq_tsum {g : Vel → ℝ} (hg : Continuous g)
    (hper : ∀ x (k : Lattice), g (x + lat k) = g x)
    (hs : Summable fun k => ‖lossCoeff g k‖) (x : Vel) (N : ℕ) :
    lossFourth g x (lossStep N) =
      ∑' k, lossM N k * (lossChar k x * lossCoeff g k).re := by
  set h := lossStep N
  have H := fun y => loss_inversion hg hper hs y
  have hsum := ((((H (x + (2 : ℝ) • h)).sub ((H (x + h)).mul_left 4)).add
    ((H x).mul_left 6)).sub ((H (x - h)).mul_left 4)).add (H (x - (2 : ℝ) • h))
  have hre := Complex.hasSum_re hsum
  have : (fun k => lossM N k * (lossChar k x * lossCoeff g k).re) =
      fun k => (lossCoeff g k * lossChar k (x + (2 : ℝ) • h) - 4 * (lossCoeff g k *
        lossChar k (x + h)) + 6 * (lossCoeff g k * lossChar k x) -
        4 * (lossCoeff g k * lossChar k (x - h)) +
        lossCoeff g k * lossChar k (x - (2 : ℝ) • h)).re := by
    funext k
    have e := loss_char_fourth k x h
    rw [loss_inner_step] at e
    have : lossCoeff g k * lossChar k (x + (2 : ℝ) • h) - 4 * (lossCoeff g k *
        lossChar k (x + h)) + 6 * (lossCoeff g k * lossChar k x) -
        4 * (lossCoeff g k * lossChar k (x - h)) +
        lossCoeff g k * lossChar k (x - (2 : ℝ) • h) =
        lossCoeff g k * (lossChar k x * ((16 * Real.sin (Real.pi * k 0 / (8 * N)) ^ 4 : ℝ) : ℂ))
        := by rw [← e]; ring
    rw [this, show lossCoeff g k * (lossChar k x *
        ((16 * Real.sin (Real.pi * k 0 / (8 * N)) ^ 4 : ℝ) : ℂ)) =
        ((16 * Real.sin (Real.pi * k 0 / (8 * N)) ^ 4 : ℝ) : ℂ) *
          (lossChar k x * lossCoeff g k) by ring, Complex.re_ofReal_mul, lossM]
  rw [this, hre.tsum_eq]
  simp [lossFourth]

/-! ### Rates -/

/-- `main(N) ≥ c N^{-5/2-η}` for every `η > 0`. -/
private theorem loss_main_ge_rpow {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ (-(5 / 2 : ℝ) - η) ≤ lossMain N := by
  refine ⟨(4 : ℝ) ^ (-(11 / 2 : ℝ)) * (η * (7 : ℝ) ^ (-η)), by positivity, fun N hN => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  unfold lossMain
  have hL1 : 1 ≤ lossL (4 * N) := loss_L_ge_one (by positivity)
  have hLe : lossL (4 * N) ≤ (7 * N) ^ η / η := by
    have h1 : lossL (4 * N) ≤ (Real.exp 1 + 4 * N) ^ η / η :=
      Real.log_le_rpow_div (by positivity) hη
    refine h1.trans (div_le_div_of_nonneg_right ?_ hη.le)
    refine Real.rpow_le_rpow (by positivity) ?_ hη.le
    have := Real.exp_one_lt_three; linarith
  have h1 : lossL (4 * N) ^ (-1 : ℝ) ≤ lossL (4 * N) ^ (-(67 / 80 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : η * (7 * N : ℝ) ^ (-η) ≤ (lossL (4 * N))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    rw [div_le_iff₀ (by positivity)]
    calc η = (lossL (4 * N))⁻¹ * (lossL (4 * N) * η) := by
          field_simp
      _ ≤ (lossL (4 * N))⁻¹ * (7 * N) ^ η := by
          gcongr; rwa [le_div_iff₀ hη] at hLe
  have e1 : (4 * N : ℝ) ^ (-(11 / 2 : ℝ)) = (4 : ℝ) ^ (-(11 / 2 : ℝ)) * (N : ℝ) ^ (-(11 / 2 : ℝ)) :=
    Real.mul_rpow (by norm_num) hN0.le
  have e2 : (7 * N : ℝ) ^ (-η) = (7 : ℝ) ^ (-η) * (N : ℝ) ^ (-η) :=
    Real.mul_rpow (by norm_num) hN0.le
  have e3 : (N : ℝ) ^ (-(5 / 2 : ℝ) - η) = (N : ℝ) ^ (3 : ℕ) * (N : ℝ) ^ (-(11 / 2 : ℝ)) *
      (N : ℝ) ^ (-η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; push_cast; ring
  rw [e3]
  rw [e2] at h2
  calc (4 : ℝ) ^ (-(11 / 2 : ℝ)) * (η * (7 : ℝ) ^ (-η)) *
        ((N : ℝ) ^ (3 : ℕ) * (N : ℝ) ^ (-(11 / 2 : ℝ)) * (N : ℝ) ^ (-η))
      = (N : ℝ) ^ (3 : ℕ) * ((4 : ℝ) ^ (-(11 / 2 : ℝ)) * (N : ℝ) ^ (-(11 / 2 : ℝ))) *
        (η * ((7 : ℝ) ^ (-η) * (N : ℝ) ^ (-η))) := by ring
    _ ≤ _ := by
        rw [← e1]
        gcongr
        exact h2.trans h1

/-- A rate `c N^p` with `p > 0` tends to infinity. -/
private theorem loss_rpow_tendsto {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    Tendsto (fun N : ℕ => c * (N : ℝ) ^ p) atTop atTop :=
  ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc

/-- From a rate valid near the focus to the limit and the infinite value at
the focus. -/
private theorem loss_limit_of_rate {F : ℝ → ℝ≥0∞} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {N₁ : ℕ} {δ : ℕ → ℝ} (hδ : ∀ N, 0 < δ N)
    (hF : ∀ N : ℕ, N₁ ≤ N → ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ≤ δ N → ENNReal.ofReal (r N) ≤ F t) :
    Tendsto F (𝓝[<] 1) (𝓝 ⊤) ∧ F 1 = ⊤ := by
  have hex : ∀ x : ℝ, ∃ N, N₁ ≤ N ∧ x < r N := fun x =>
    ((hr.eventually_gt_atTop x).and (eventually_ge_atTop N₁)).exists.imp fun N h => ⟨h.2, h.1⟩
  constructor
  · rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro x
    obtain ⟨N, hN, hx⟩ := hex x
    have hmem : Ioo (max (1 - δ N) 0) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Ioo_mem_nhdsLT (max_lt (by linarith [hδ N]) one_pos)
    filter_upwards [hmem] with t ht
    have h1 := hF N hN t ⟨(le_max_right _ _).trans ht.1.le, ht.2.le⟩
      (by linarith [(le_max_left (1 - δ N) 0).trans_lt ht.1])
    refine lt_of_lt_of_le ?_ h1
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt x.2 hx)).mpr hx
  · refine ENNReal.eq_top_of_forall_nnreal_le fun x => ?_
    obtain ⟨N, hN, hx⟩ := hex x
    refine le_trans ?_ (hF N hN 1 ⟨zero_le_one, le_rfl⟩ (by linarith [hδ N]))
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hx.le

/-! ### The sign summed against the stencil -/

/-- The threshold `δ(N) = c₀ (4N² + 1)^{-5/2}` on `1 - t`. -/
def lossDelta (c₀ : ℝ) (N : ℕ) : ℝ := c₀ * (4 * (N : ℝ) ^ 2 + 1) ^ (-(5 / 2 : ℝ))

private theorem loss_delta_pos {c₀ : ℝ} (hc₀ : 0 < c₀) (N : ℕ) : 0 < lossDelta c₀ N := by
  unfold lossDelta; positivity

/-- Below `δ(N)` the time condition of the sign holds for `1 ≤ |k| ≤ 4N²`. -/
private theorem loss_delta_le {c₀ : ℝ} (hc₀ : 0 < c₀) {N : ℕ} {k : Lattice} (h1 : 1 ≤ ‖lat k‖)
    (h2 : ‖lat k‖ ≤ 4 * (N : ℝ) ^ 2) :
    lossDelta c₀ N ≤ c₀ * ‖lat k‖ ^ (-(5 / 2 : ℝ)) * lossL ‖lat k‖ ^ (1 / 16 : ℝ) := by
  unfold lossDelta
  have hL : 1 ≤ lossL ‖lat k‖ ^ (1 / 16 : ℝ) :=
    Real.one_le_rpow (loss_L_ge_one (norm_nonneg _)) (by norm_num)
  have hk : (4 * (N : ℝ) ^ 2 + 1) ^ (-(5 / 2 : ℝ)) ≤ ‖lat k‖ ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  calc c₀ * (4 * (N : ℝ) ^ 2 + 1) ^ (-(5 / 2 : ℝ)) ≤ c₀ * ‖lat k‖ ^ (-(5 / 2 : ℝ)) * 1 := by
        rw [mul_one]; gcongr
    _ ≤ _ := by gcongr

/-- The sign summed against the stencil: for `N` large and `1 - t ≤ δ(N)`, at
every `|v| ≤ 1` the moving-frame fourth difference of the coefficients is at
most `-(c₁ε²/32) main(N)`. -/
theorem loss_sign_sum {d : ℝ} (hin : LossInputs d) (hd : 0 < d) :
    ∃ c₀ c : ℝ, 0 < c₀ ∧ 0 < c ∧ ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ≤ lossDelta c₀ N → ∀ v : Vel, ‖v‖ ≤ 1 →
        ∑' k, lossM N k * (lossChar k (-((1 - t) • v)) * xCoeff (slabSol d t) k v).re ≤
          -(c * lossMain N) := by
  obtain ⟨C, hC, hcoeff⟩ := hin.coeff
  obtain ⟨c₀, c₁, K₀, hc₀, hc₁, hsign⟩ := hin.sign
  obtain ⟨N₁, hN₁, hN⟩ := loss_stencil_lower (C := C) (c := c₁ * d ^ 2) (K₀ := max K₀ 1) hC
    (by positivity)
  refine ⟨c₀, c₁ * d ^ 2 / 32, hc₀, by positivity, N₁, hN₁, fun N hNN t ht htδ v hv => ?_⟩
  have := hN N hNN (fun k => lossChar k (-((1 - t) • v)) * xCoeff (slabSol d t) k v)
    (fun k => by
      rw [norm_mul, loss_norm_char, one_mul]
      exact hcoeff t ⟨ht.1, ht.2.trans one_le_two⟩ k v)
    (fun k hk1 hk2 => by
      have hs := hsign t ht k ((le_max_left _ _).trans hk1)
        (htδ.trans (loss_delta_le hc₀ ((le_max_right _ _).trans hk1) hk2)) v hv
      rw [loss_char_neg, inner_smul_right] at *
      convert hs using 1)
  convert this using 1

/-! ### The Hölder loss -/

/-- The rate (4.10) for the `C^{2,α}` norm at zero velocity:
`‖f(t,·,0)‖_{C^{2,α}(U)} ≥ c N^{2+α} main(N)` for `1 - t ≤ δ(N)`. -/
theorem loss_holder_rate {d : ℝ} (hin : LossInputs d) (hd : 0 < d) {U : Set Vel}
    (hU : IsOpen U) (h0 : (0 : Vel) ∈ U) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ≤ δ N →
        ENNReal.ofReal (c * ((8 * N : ℝ) ^ (2 + α) * lossMain N)) ≤
          holderNorm α U (fun x => slabSol d t x 0) := by
  obtain ⟨c₀, c, hc₀, hc, N₁, hN₁, hsum⟩ := loss_sign_sum hin hd
  obtain ⟨C, hC, hcoeff⟩ := hin.coeff
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨c / 32, by positivity, max N₁ (⌈1 / r⌉₊ + 1), lossDelta c₀, loss_delta_pos hc₀,
    fun N hN t ht htδ => ?_⟩
  have hN1 : 1 ≤ N := hN₁.trans ((le_max_left _ _).trans hN)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hNr' : 1 / r < N := by
    have : ⌈1 / r⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
    have h2 := Nat.le_ceil (1 / r)
    have h3 : ((⌈1 / r⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at h3
    linarith
  set g : Vel → ℝ := fun x => slabSol d t x 0
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht.2.trans one_le_two⟩
  have hg2 : ContDiff ℝ 2 g := hin.c2 t ht2 0
  have hper : ∀ x (k : Lattice), g (x + lat k) = g x := fun x k => hin.periodic t x 0 k
  have hs : Summable fun k => ‖lossCoeff g k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hcoeff t ht2 k 0)
      (loss_d_summable.mul_left C)
  have hfour := loss_fourth_eq_tsum hg2.continuous hper hs 0 N
  have hlow := hsum N ((le_max_left _ _).trans hN) t ht htδ 0 (by simp)
  simp only [smul_zero, neg_zero] at hlow
  have hF : c * lossMain N ≤ |lossFourth g 0 (lossStep N)| := by
    rw [hfour]
    have := neg_le_neg hlow
    rw [neg_neg] at this
    exact this.trans (neg_le_abs _)
  -- the local upper bound
  have hseg : ∀ s : ℝ, |s| ≤ 2 → (0 : Vel) + s • lossStep N ∈ U := by
    intro s hs2
    apply hball
    rw [Metric.mem_ball, dist_zero_right, zero_add, norm_smul, loss_norm_step, Real.norm_eq_abs]
    calc |s| * (1 / (8 * N)) ≤ 2 * (1 / (8 * N)) := by gcongr
      _ = 1 / (4 * N) := by ring
      _ < r := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hr] at hNr'
          nlinarith
  have hup := loss_fourth_le_holder hg2 hα hα1 hseg
  rw [loss_norm_step] at hup
  set H := holderNorm α U g
  by_cases hH : H = ⊤
  · rw [hH]; exact le_top
  have hρ : (0 : ℝ) < (1 / (8 * N)) ^ (2 + α) := by positivity
  have h1 : ENNReal.ofReal (c * lossMain N) ≤ ENNReal.ofReal (32 * H.toReal * (1 / (8 * N)) ^ (2 + α)) := by
    refine (ENNReal.ofReal_le_ofReal hF).trans (hup.trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal hH]
    simp
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [← ENNReal.ofReal_toReal hH]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (1 / (8 * N : ℝ)) ^ (2 + α) * (8 * N : ℝ) ^ (2 + α) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    rw [show 1 / (8 * N : ℝ) * (8 * N) = 1 by field_simp]
    exact Real.one_rpow _
  have hpos : (0 : ℝ) < (8 * N : ℝ) ^ (2 + α) := by positivity
  calc c / 32 * ((8 * N : ℝ) ^ (2 + α) * lossMain N)
      = (c * lossMain N) * (8 * N : ℝ) ^ (2 + α) / 32 := by ring
    _ ≤ (32 * H.toReal * (1 / (8 * N)) ^ (2 + α)) * (8 * N : ℝ) ^ (2 + α) / 32 := by gcongr
    _ = H.toReal := by rw [mul_assoc, e]; ring

/-! ### The Sobolev loss -/

/-- The Sobolev weight `(1 + 4π²|k|²)^s`. -/
private def loss_w (s : ℝ) (k : Lattice) : ℝ := (1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ s

private theorem loss_w_pos (s : ℝ) (k : Lattice) : 0 < loss_w s k := by unfold loss_w; positivity

private theorem loss_w_inv_le (s : ℝ) (hs : 0 ≤ s) (k : Lattice) :
    1 / loss_w s k ≤ (1 + ‖lat k‖ ^ 2) ^ (-s) := by
  unfold loss_w
  rw [Real.rpow_neg (by positivity), one_div]
  refine inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) ?_ hs)
  have : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith [sq_nonneg ‖lat k‖]

private theorem loss_w_inv_summable {s : ℝ} (hs : 3 / 2 < s) : Summable fun k => 1 / loss_w s k :=
  (loss_summable hs).of_nonneg_of_le (fun k => (one_div_pos.mpr (loss_w_pos s k)).le)
    (loss_w_inv_le s (by linarith))

/-- The mixed norm is monotone in the order. -/
private theorem loss_mixed_mono (g : Vel → Vel → ℝ) {s s' : ℝ} (h : s ≤ s') :
    mixedSobolevSq s g ≤ mixedSobolevSq s' g := by
  unfold mixedSobolevSq
  refine tsum_le_tsum fun k => lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ?_ h) (by positivity)
  nlinarith [sq_nonneg ‖lat k‖, Real.pi_pos]

/-- Cauchy–Schwarz against the Sobolev weight. -/
private theorem loss_cs {s : ℝ} (hs : 3 / 2 < s) {m : Lattice → ℝ} (hm0 : ∀ k, 0 ≤ m k)
    (hm : ∀ k, m k ≤ 16) {b : Lattice → ℂ} (hb : Summable fun k => loss_w s k * ‖b k‖ ^ 2) :
    Summable (fun k => ‖b k‖) ∧ Summable (fun k => m k * ‖b k‖) ∧
      (∑' k, m k * ‖b k‖) ^ 2 ≤
        (∑' k, m k ^ 2 / loss_w s k) * ∑' k, loss_w s k * ‖b k‖ ^ 2 := by
  have hwi := loss_w_inv_summable hs
  have hA : Summable fun k => m k ^ 2 / loss_w s k := by
    refine (hwi.mul_left 256).of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _)
      (loss_w_pos s k).le) fun k => ?_
    rw [div_eq_mul_one_div]
    have := (one_div_pos.mpr (loss_w_pos s k)).le
    have : m k ^ 2 ≤ 256 := by nlinarith [hm0 k, hm k]
    gcongr
  -- the elementary inequality `2xy ≤ λx²/w + w y²/λ`
  have amgm : ∀ (x y lam w : ℝ), 0 < lam → 0 < w →
      x * y ≤ (lam * (x ^ 2 / w) + w * y ^ 2 / lam) / 2 := by
    intro x y lam w hl hw
    have h := sq_nonneg (lam * x - w * y)
    have e : (lam * (x ^ 2 / w) + w * y ^ 2 / lam) / 2 - x * y =
        (lam * x - w * y) ^ 2 / (2 * lam * w) := by field_simp; ring
    have : 0 ≤ (lam * x - w * y) ^ 2 / (2 * lam * w) := by positivity
    linarith
  have hsumL : ∀ lam : ℝ, 0 < lam → Summable (fun k => m k * ‖b k‖) ∧
      ∑' k, m k * ‖b k‖ ≤ (lam * ∑' k, m k ^ 2 / loss_w s k +
        (∑' k, loss_w s k * ‖b k‖ ^ 2) / lam) / 2 := by
    intro lam hl
    have hR : Summable fun k => (lam * (m k ^ 2 / loss_w s k) + loss_w s k * ‖b k‖ ^ 2 / lam) / 2 :=
      ((hA.mul_left lam).add (hb.div_const lam)).div_const 2
    have hle : ∀ k, m k * ‖b k‖ ≤
        (lam * (m k ^ 2 / loss_w s k) + loss_w s k * ‖b k‖ ^ 2 / lam) / 2 :=
      fun k => amgm _ _ _ _ hl (loss_w_pos s k)
    have hS : Summable fun k => m k * ‖b k‖ :=
      hR.of_nonneg_of_le (fun k => mul_nonneg (hm0 k) (norm_nonneg _)) hle
    refine ⟨hS, (hS.tsum_le_tsum hle hR).trans (le_of_eq ?_)⟩
    rw [tsum_div_const, (hA.mul_left lam).tsum_add (hb.div_const lam), tsum_mul_left,
      tsum_div_const]
  have hb1 : Summable fun k => ‖b k‖ := by
    have hR : Summable fun k => (1 * (1 ^ 2 / loss_w s k) + loss_w s k * ‖b k‖ ^ 2 / 1) / 2 :=
      ((hwi.congr fun k => by ring).add (hb.div_const 1)).div_const 2
    refine hR.of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_
    have := amgm 1 ‖b k‖ 1 (loss_w s k) one_pos (loss_w_pos s k)
    linarith
  refine ⟨hb1, (hsumL 1 one_pos).1, ?_⟩
  set S := ∑' k, m k * ‖b k‖
  set A := ∑' k, m k ^ 2 / loss_w s k
  set W := ∑' k, loss_w s k * ‖b k‖ ^ 2
  have hS0 : 0 ≤ S := tsum_nonneg fun k => mul_nonneg (hm0 k) (norm_nonneg _)
  have hA0 : 0 ≤ A := tsum_nonneg fun k => div_nonneg (sq_nonneg _) (loss_w_pos s k).le
  have hW0 : 0 ≤ W := tsum_nonneg fun k => mul_nonneg (loss_w_pos s k).le (sq_nonneg _)
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS]; simp; positivity
  rcases hA0.eq_or_lt with hA' | hA'
  · -- then `S ≤ W/(2λ)` for every `λ`, so `S = 0`
    exfalso
    have h := (hsumL (W / S + 1) (by positivity)).2
    rw [← hA', mul_zero, zero_add] at h
    have : W / (W / S + 1) / 2 < S := by
      rw [div_div, div_lt_iff₀ (by positivity)]
      have : W < S * ((W / S + 1) * 2) := by
        rw [show S * ((W / S + 1) * 2) = 2 * W + 2 * S by field_simp]
        linarith
      linarith
    linarith
  · have h := (hsumL (S / A) (by positivity)).2
    have e : (S / A * A + W / (S / A)) / 2 = (S + W * A / S) / 2 := by field_simp
    rw [e] at h
    have : S ≤ W * A / S := by linarith
    rw [le_div_iff₀ hS] at this
    nlinarith

/-- The constant of the Cauchy–Schwarz sum: `∑ m_k² / w_k ≤ D N^{-(s+1)}`
for `4 < s ≤ 5`. -/
private theorem loss_symbol_sum {s : ℝ} (hs4 : 4 < s) (hs5 : s ≤ 5) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N →
      ∑' k, lossM N k ^ 2 / loss_w s k ≤ D * (N : ℝ) ^ (-(s + 1)) := by
  set a := (s + 1) / 2 with ha
  have hsa : 3 / 2 < s - a := by rw [ha]; linarith
  have hsum := loss_summable hsa
  set S := ∑' k : Lattice, (1 + ‖lat k‖ ^ 2) ^ (-(s - a))
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨(16 : ℝ) ^ ((4 - a) / 2) * (Real.pi / 4) ^ (2 * a) * S + 1, by positivity,
    fun N hN => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hpt : ∀ k, lossM N k ^ 2 / loss_w s k ≤
      ((16 : ℝ) ^ ((4 - a) / 2) * (Real.pi / 4) ^ (2 * a) * (N : ℝ) ^ (-(s + 1))) *
        (1 + ‖lat k‖ ^ 2) ^ (-(s - a)) := by
    intro k
    have hm0 := loss_m_nonneg N k
    set y := Real.pi * ‖lat k‖ / (4 * N)
    have hy0 : 0 ≤ y := by positivity
    have hm1 : lossM N k ^ 2 ≤ (16 : ℝ) ^ ((4 - a) / 2) * (y ^ 4) ^ (a / 2) := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp; positivity
      have e : lossM N k ^ 2 = lossM N k ^ ((4 - a) / 2) * lossM N k ^ (a / 2) := by
        rw [← Real.rpow_add h0, show (4 - a) / 2 + a / 2 = ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [e]
      exact mul_le_mul (Real.rpow_le_rpow (z := (4 - a) / 2) hm0 (loss_m_le N k) (by rw [ha]; linarith))
        (Real.rpow_le_rpow (z := a / 2) hm0 (loss_m_le_low N k) (by rw [ha]; linarith))
        (by positivity) (by positivity)
    have hy : (y ^ 4) ^ (a / 2) = (Real.pi / 4) ^ (2 * a) * (N : ℝ) ^ (-(s + 1)) *
        (‖lat k‖ ^ 2) ^ a := by
      have hy' : y = (Real.pi / 4) * ‖lat k‖ * (N : ℝ)⁻¹ := by simp only [y]; field_simp
      calc (y ^ 4) ^ (a / 2) = y ^ (2 * a) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; congr 1; push_cast; ring
        _ = (Real.pi / 4) ^ (2 * a) * ‖lat k‖ ^ (2 * a) * ((N : ℝ)⁻¹) ^ (2 * a) := by
            rw [hy', Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (norm_nonneg _)]
        _ = _ := by
            rw [Real.inv_rpow hN0.le, ← Real.rpow_neg hN0.le, ← Real.rpow_natCast ‖lat k‖ 2,
              ← Real.rpow_mul (norm_nonneg _), show -(2 * a) = -(s + 1) by rw [ha]; ring]
            push_cast; ring
    have hk : (‖lat k‖ ^ 2) ^ a * (1 / loss_w s k) ≤ (1 + ‖lat k‖ ^ 2) ^ (-(s - a)) := by
      have h1 : (‖lat k‖ ^ 2) ^ a ≤ (1 + ‖lat k‖ ^ 2) ^ a :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by rw [ha]; linarith)
      calc (‖lat k‖ ^ 2) ^ a * (1 / loss_w s k) ≤ (1 + ‖lat k‖ ^ 2) ^ a * (1 + ‖lat k‖ ^ 2) ^ (-s) :=
            mul_le_mul h1 (loss_w_inv_le s (by linarith) k)
              (one_div_pos.mpr (loss_w_pos s k)).le (by positivity)
        _ = _ := by rw [← Real.rpow_add (by positivity)]; ring_nf
    calc lossM N k ^ 2 / loss_w s k = lossM N k ^ 2 * (1 / loss_w s k) := by ring
      _ ≤ (16 : ℝ) ^ ((4 - a) / 2) * (y ^ 4) ^ (a / 2) * (1 / loss_w s k) :=
          mul_le_mul_of_nonneg_right hm1 (one_div_pos.mpr (loss_w_pos s k)).le
      _ = ((16 : ℝ) ^ ((4 - a) / 2) * (Real.pi / 4) ^ (2 * a) * (N : ℝ) ^ (-(s + 1))) *
          ((‖lat k‖ ^ 2) ^ a * (1 / loss_w s k)) := by rw [hy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  have hA : Summable fun k => lossM N k ^ 2 / loss_w s k :=
    (hsum.mul_left _).of_nonneg_of_le
      (fun k => div_nonneg (sq_nonneg _) (loss_w_pos s k).le) hpt
  calc ∑' k, lossM N k ^ 2 / loss_w s k ≤ ∑' k,
        ((16 : ℝ) ^ ((4 - a) / 2) * (Real.pi / 4) ^ (2 * a) * (N : ℝ) ^ (-(s + 1))) *
          (1 + ‖lat k‖ ^ 2) ^ (-(s - a)) := hA.tsum_le_tsum hpt (hsum.mul_left _)
    _ = ((16 : ℝ) ^ ((4 - a) / 2) * (Real.pi / 4) ^ (2 * a) * S) * (N : ℝ) ^ (-(s + 1)) := by
        rw [tsum_mul_left]; ring
    _ ≤ _ := by gcongr; linarith

/-- A non-summable non-negative family has infinite `ENNReal` sum. -/
private theorem loss_tsum_ofReal_top {f : Lattice → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : ¬ Summable f) :
    ∑' k, ENNReal.ofReal (f k) = ⊤ := by
  by_contra h
  exact hs ((ENNReal.summable_toReal h).congr fun k => ENNReal.toReal_ofReal (hf k))

/-- The lower bound on one velocity slice: a fourth difference of size `X`
forces `‖g‖²_{H^s} ≥ X² / D'` whenever `∑ m_k²/w_k ≤ D'`. -/
private theorem loss_slice_lower {g : Vel → ℝ} (hg : Continuous g)
    (hper : ∀ x (k : Lattice), g (x + lat k) = g x) {s : ℝ} (hs : 3 / 2 < s) (N : ℕ) (x₀ : Vel)
    {X D' : ℝ} (hX : 0 ≤ X) (hD' : 0 < D') (hfour : X ≤ |lossFourth g x₀ (lossStep N)|)
    (hA : ∑' k, lossM N k ^ 2 / loss_w s k ≤ D') :
    ENNReal.ofReal (X ^ 2 / D') ≤ ∑' k, ENNReal.ofReal (loss_w s k * ‖lossCoeff g k‖ ^ 2) := by
  by_cases hsum : Summable (fun k => loss_w s k * ‖lossCoeff g k‖ ^ 2)
  · obtain ⟨hb1, hmb, hcs⟩ := loss_cs hs (loss_m_nonneg N) (loss_m_le N) hsum
    have hf := loss_fourth_eq_tsum hg hper hb1 x₀ N
    have hle : ∀ k, |lossM N k * (lossChar k x₀ * lossCoeff g k).re| ≤
        lossM N k * ‖lossCoeff g k‖ := by
      intro k
      rw [abs_mul, abs_of_nonneg (loss_m_nonneg N k)]
      refine mul_le_mul_of_nonneg_left ?_ (loss_m_nonneg N k)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, loss_norm_char, one_mul]
    have hfs : Summable fun k => lossM N k * (lossChar k x₀ * lossCoeff g k).re :=
      Summable.of_norm_bounded hmb fun k => by rw [Real.norm_eq_abs]; exact hle k
    have h1 : |lossFourth g x₀ (lossStep N)| ≤ ∑' k, lossM N k * ‖lossCoeff g k‖ := by
      rw [hf, abs_le]
      constructor
      · rw [← tsum_neg]
        exact hmb.neg.tsum_le_tsum (fun k => (abs_le.mp (hle k)).1) hfs
      · exact hfs.tsum_le_tsum (fun k => (abs_le.mp (hle k)).2) hmb
    have hW0 : 0 ≤ ∑' k, loss_w s k * ‖lossCoeff g k‖ ^ 2 :=
      tsum_nonneg fun k => mul_nonneg (loss_w_pos s k).le (sq_nonneg _)
    have hA0 : 0 ≤ ∑' k, lossM N k ^ 2 / loss_w s k :=
      tsum_nonneg fun k => div_nonneg (sq_nonneg _) (loss_w_pos s k).le
    have hX2 : X ^ 2 ≤ D' * ∑' k, loss_w s k * ‖lossCoeff g k‖ ^ 2 := by
      have h2 : X ≤ ∑' k, lossM N k * ‖lossCoeff g k‖ := hfour.trans h1
      calc X ^ 2 ≤ (∑' k, lossM N k * ‖lossCoeff g k‖) ^ 2 := pow_le_pow_left₀ hX h2 2
        _ ≤ _ := hcs
        _ ≤ _ := mul_le_mul_of_nonneg_right hA hW0
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (loss_w_pos s k).le (sq_nonneg _))
      hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hD']
    linarith
  · rw [loss_tsum_ofReal_top (fun k => mul_nonneg (loss_w_pos s k).le (sq_nonneg _)) hsum]
    exact le_top

/-- Measurability in velocity of the weighted squared coefficients. -/
private theorem loss_coeff_measurable {G : Vel → Vel → ℝ} (hG : Measurable fun z : Vel × Vel => G z.1 z.2)
    (s : ℝ) (k : Lattice) :
    Measurable fun v => ENNReal.ofReal (loss_w s k * ‖xCoeff G k v‖ ^ 2) := by
  have hint : Measurable fun z : Vel × Vel =>
      Complex.exp (-(2 * Real.pi * ⟪lat k, z.1⟫ : ℝ) * Complex.I) * (G z.1 z.2 : ℂ) := by
    refine Measurable.mul ?_ (Complex.measurable_ofReal.comp hG)
    exact (by fun_prop : Continuous fun z : Vel × Vel =>
      Complex.exp (-(2 * Real.pi * ⟪lat k, z.1⟫ : ℝ) * Complex.I)).measurable
  have hsm := StronglyMeasurable.integral_prod_left (μ := volume.restrict cell)
    (f := fun x v => Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) * (G x v : ℂ))
    hint.stronglyMeasurable
  exact ((hsm.measurable.norm.pow_const 2).const_mul _).ennreal_ofReal

/-- Finiteness of the localised mixed Sobolev norm for `s ≤ 8` of a function
which is `C⁸` in phase, periodic in position and supported in a bounded set
of velocities. -/
private theorem loss_mixed_lt_top {g : Vel → Vel → ℝ} (hg : ContDiff ℝ 8 (fun z : Vel × Vel => g z.1 z.2))
    (hper : ∀ x v (k : Lattice), g (x + lat k) v = g x v) {R : ℝ}
    (hR : ∀ x v, R < ‖v‖ → g x v = 0) {s : ℝ} (hs : s ≤ 8) : mixedSobolevSq s g < ⊤ := by
  obtain ⟨C, hC⟩ := loss_slice_bound hg hper hR hs
  have hmeas := loss_coeff_measurable (G := g) hg.continuous.measurable s
  unfold mixedSobolevSq
  rw [← lintegral_tsum (f := fun k v => ENNReal.ofReal
    ((1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ s * ‖xCoeff g k v‖ ^ 2))
    fun k => (hmeas k).aemeasurable]
  calc ∫⁻ v, ∑' k, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ s * ‖xCoeff g k v‖ ^ 2)
      ≤ ∫⁻ v, (Metric.closedBall (0 : Vel) R).indicator (fun _ => ENNReal.ofReal C) v :=
        lintegral_mono hC
    _ = ENNReal.ofReal C * volume (Metric.closedBall (0 : Vel) R) :=
        lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

/-- The rate (4.10) for the localised mixed norm, `4 < s ≤ 5`:
`‖χf(t)‖²_{L²_v H^s_x} ≥ c main(N)² N^{s+1}` for `1 - t ≤ δ(N)`. -/
theorem loss_sobolev_rate {d : ℝ} (hin : LossInputs d) (hd : 0 < d) {χ : Vel → Vel → ℝ}
    (hχ : Cutoff χ) {s : ℝ} (hs4 : 4 < s) (hs5 : s ≤ 5) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ≤ δ N →
        ENNReal.ofReal (c * (lossMain N ^ 2 * (N : ℝ) ^ (s + 1))) ≤
          mixedSobolevSq s (fun x v => χ x v * slabSol d t x v) := by
  obtain ⟨c₀, c, hc₀, hc, N₁, hN₁, hsum⟩ := loss_sign_sum hin hd
  obtain ⟨C, hC, hcoeff⟩ := hin.coeff
  obtain ⟨D, hD, hDN⟩ := loss_symbol_sum hs4 hs5
  obtain ⟨r, hr, hone⟩ := hχ.one
  set ρ := min (r / 2) 1
  have hρ : 0 < ρ := by positivity
  set V := (volume (Metric.closedBall (0 : Vel) ρ)).toReal
  have hVfin : volume (Metric.closedBall (0 : Vel) ρ) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 hρ).ne' hVfin
  refine ⟨c ^ 2 * V / D, by positivity, max N₁ (⌈1 / r⌉₊ + 1), lossDelta c₀,
    loss_delta_pos hc₀, fun N hN t ht htδ => ?_⟩
  have hN1 : 1 ≤ N := hN₁.trans ((le_max_left _ _).trans hN)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hNr' : 1 / r < N := by
    have : ⌈1 / r⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
    have h2 := Nat.le_ceil (1 / r)
    have h3 : ((⌈1 / r⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at h3
    linarith
  have hstep : 2 * ‖lossStep N‖ < r / 2 := by
    rw [loss_norm_step]
    rw [div_lt_iff₀ hr] at hNr'
    rw [show 2 * (1 / (8 * (N : ℝ))) = 1 / (4 * N) by ring, div_lt_div_iff₀ (by positivity)
      (by norm_num)]
    nlinarith
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht.2.trans one_le_two⟩
  set G : Vel → Vel → ℝ := fun x v => χ x v * slabSol d t x v
  have hGm : Measurable fun z : Vel × Vel => G z.1 z.2 := by
    have h1 : Measurable fun z : Vel × Vel => χ z.1 z.2 := hχ.smooth.continuous.measurable
    have h2 : Measurable fun z : Vel × Vel => slabSol d t z.1 z.2 :=
      hin.borel.comp (measurable_const.prodMk measurable_id)
    exact h1.mul h2
  -- the bound on each slice
  set R := c ^ 2 * lossMain N ^ 2 * (N : ℝ) ^ (s + 1) / D
  have hslice : ∀ v ∈ Metric.closedBall (0 : Vel) ρ,
      ENNReal.ofReal R ≤ ∑' k, ENNReal.ofReal (loss_w s k * ‖xCoeff G k v‖ ^ 2) := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hv1 : ‖v‖ ≤ 1 := hv.trans (min_le_right _ _)
    have hvr : ‖v‖ ≤ r / 2 := hv.trans (min_le_left _ _)
    set f : Vel → ℝ := fun x => slabSol d t x v
    have hfc : Continuous f := hin.cont.comp_continuous
      (by fun_prop : Continuous fun y : Vel => ((t, y, v) : ℝ × Vel × Vel))
      (fun y => ⟨ht2, mem_univ _⟩)
    have hperf : ∀ x (k : Lattice), f (x + lat k) = f x := fun x k => hin.periodic t x v k
    have hsf : Summable fun k => ‖lossCoeff f k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hcoeff t ht2 k v)
        (loss_d_summable.mul_left C)
    set x₀ : Vel := -((1 - t) • v)
    set h := lossStep N
    have hfour := loss_fourth_eq_tsum hfc hperf hsf x₀ N
    have hlow := hsum N ((le_max_left _ _).trans hN) t ht htδ v hv1
    have hX : c * lossMain N ≤ |lossFourth f x₀ h| := by
      rw [hfour]
      have := neg_le_neg hlow
      rw [neg_neg] at this
      exact this.trans (neg_le_abs _)
    -- the cutoff is one at the points of the stencil
    have hx₀ : ‖x₀‖ ≤ r / 2 := by
      simp only [x₀, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have : 1 - t ≤ 1 := by linarith [ht.1]
      calc (1 - t) * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
        _ ≤ r / 2 := by rw [one_mul]; exact hvr
    have hpts : ∀ y : Vel, ‖y‖ ≤ 2 * ‖h‖ → χ (x₀ + y) v = 1 := by
      intro y hy
      refine hone _ _ ?_ (by linarith)
      calc ‖x₀ + y‖ ≤ ‖x₀‖ + ‖y‖ := norm_add_le _ _
        _ < r := by linarith
    have hh0 := norm_nonneg h
    have p1 := hpts ((2 : ℝ) • h) (by rw [norm_smul]; simp)
    have p2 := hpts h (by linarith)
    have p0 := hpts 0 (by simp)
    have p3 := hpts (-h) (by rw [norm_neg]; linarith)
    have p4 := hpts (-((2 : ℝ) • h)) (by rw [norm_neg, norm_smul]; simp)
    rw [add_zero] at p0
    rw [← sub_eq_add_neg] at p3 p4
    set gv : Vel → ℝ := fun x => G x v
    have heq : lossFourth gv x₀ h = lossFourth f x₀ h := by
      simp only [lossFourth, gv, G, f, p1, p2, p0, p3, p4, one_mul]
    have hgc : Continuous gv :=
      (hχ.smooth.continuous.comp (by fun_prop : Continuous fun x : Vel => (x, v))).mul hfc
    have hgper : ∀ x (k : Lattice), gv (x + lat k) = gv x := by
      intro x k; simp only [gv, G, hχ.periodic x v k, hin.periodic t x v k]
    have hD' : 0 < D * (N : ℝ) ^ (-(s + 1)) := by positivity
    have hm0 : 0 < lossMain N := lt_of_lt_of_le (by positivity) (loss_main_ge hN1)
    have key := loss_slice_lower hgc hgper (by linarith) N x₀ (by positivity) hD'
      (heq ▸ hX) (hDN N hN1)
    refine le_trans (le_of_eq ?_) key
    congr 1
    simp only [R]
    rw [Real.rpow_neg hN0.le]
    have : (0 : ℝ) < (N : ℝ) ^ (s + 1) := by positivity
    field_simp
  -- integrate over the velocity ball
  have hmix : mixedSobolevSq s G =
      ∫⁻ v, ∑' k, ENNReal.ofReal (loss_w s k * ‖xCoeff G k v‖ ^ 2) := by
    rw [lintegral_tsum fun k => (loss_coeff_measurable hGm s k).aemeasurable]
    rfl
  rw [hmix]
  calc ENNReal.ofReal (c ^ 2 * V / D * (lossMain N ^ 2 * (N : ℝ) ^ (s + 1)))
      = ENNReal.ofReal R * volume (Metric.closedBall (0 : Vel) ρ) := by
        rw [← ENNReal.ofReal_toReal hVfin, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [R, V]
        ring
    _ = ∫⁻ v, (Metric.closedBall (0 : Vel) ρ).indicator (fun _ => ENNReal.ofReal R) v :=
        (lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _).symm
    _ ≤ _ := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ Metric.closedBall (0 : Vel) ρ
        · rw [indicator_of_mem hv]; exact hslice v hv
        · rw [indicator_of_notMem hv]; exact bot_le

/-! ### The rates tend to infinity -/

private theorem loss_holder_rate_tendsto {c α : ℝ} (hc : 0 < c) (hα : 1 / 2 < α) :
    Tendsto (fun N : ℕ => c * ((8 * N : ℝ) ^ (2 + α) * lossMain N)) atTop atTop := by
  set η := (α - 1 / 2) / 2
  obtain ⟨c₂, hc₂, hmain⟩ := loss_main_ge_rpow (η := η) (by simp only [η]; linarith)
  refine tendsto_atTop_mono' _ ?_ (loss_rpow_tendsto (c := c * (8 : ℝ) ^ (2 + α) * c₂)
    (p := η) (by positivity) (by simp only [η]; linarith))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have e : (N : ℝ) ^ η = (N : ℝ) ^ (2 + α) * (N : ℝ) ^ (-(5 / 2 : ℝ) - η) := by
    rw [← Real.rpow_add hN0]; congr 1; simp only [η]; ring
  rw [e, Real.mul_rpow (by norm_num) hN0.le]
  have := hmain N hN
  have h8 : (0 : ℝ) ≤ (8 : ℝ) ^ (2 + α) * (N : ℝ) ^ (2 + α) := by positivity
  calc c * (8 : ℝ) ^ (2 + α) * c₂ * ((N : ℝ) ^ (2 + α) * (N : ℝ) ^ (-(5 / 2 : ℝ) - η))
      = c * ((8 : ℝ) ^ (2 + α) * (N : ℝ) ^ (2 + α) * (c₂ * (N : ℝ) ^ (-(5 / 2 : ℝ) - η))) := by
        ring
    _ ≤ _ := by gcongr

private theorem loss_sobolev_rate_tendsto {c s : ℝ} (hc : 0 < c) (hs : 4 < s) :
    Tendsto (fun N : ℕ => c * (lossMain N ^ 2 * (N : ℝ) ^ (s + 1))) atTop atTop := by
  set η := (s - 4) / 4
  obtain ⟨c₂, hc₂, hmain⟩ := loss_main_ge_rpow (η := η) (by simp only [η]; linarith)
  refine tendsto_atTop_mono' _ ?_ (loss_rpow_tendsto (c := c * c₂ ^ 2)
    (p := (s - 4) / 2) (by positivity) (by linarith))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have e : (N : ℝ) ^ ((s - 4) / 2) = ((N : ℝ) ^ (-(5 / 2 : ℝ) - η)) ^ 2 * (N : ℝ) ^ (s + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    congr 1; simp only [η]; push_cast; ring
  rw [e]
  have h1 := hmain N hN
  have h2 : (c₂ * (N : ℝ) ^ (-(5 / 2 : ℝ) - η)) ^ 2 ≤ lossMain N ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  calc c * c₂ ^ 2 * (((N : ℝ) ^ (-(5 / 2 : ℝ) - η)) ^ 2 * (N : ℝ) ^ (s + 1))
      = c * ((c₂ * (N : ℝ) ^ (-(5 / 2 : ℝ) - η)) ^ 2 * (N : ℝ) ^ (s + 1)) := by ring
    _ ≤ _ := by gcongr

/-! ### The losses (1.4) and (1.5) -/

/-- §4.5: the losses (1.4) and (1.5) for the slab solution. At zero velocity the
local `C^{2,α}` norm, `1/2 < α < 1`, tends to infinity as `t ↑ 1`, is finite
before and infinite at the focusing time. After a phase cutoff the
`L²_v H^s_x` norm, `4 < s ≤ 8`, tends to infinity as `t ↑ 1` and is finite
before, and it is infinite at the focusing time for every `s > 4`. -/
theorem slab_losses_of (h_smooth : LossGapSmooth)
    (h_continuous : LossGapContinuous) (h_coeff : LossGapCoeff) (h_C2 : LossGapC2)
    (h_sign : LossGapSign) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    (∀ U : Set Vel, IsOpen U → (0 : Vel) ∈ U → ∀ α : ℝ, 1 / 2 < α → α < 1 →
      Tendsto (fun t => holderNorm α U (fun x => slabSol d t x 0)) (𝓝[<] 1) (𝓝 ⊤) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, holderNorm α U (fun x => slabSol d t x 0) < ⊤) ∧
      holderNorm α U (fun x => slabSol d 1 x 0) = ⊤) ∧
    ∀ χ, Cutoff χ →
      (∀ s : ℝ, 4 < s → s ≤ 8 →
        Tendsto (fun t => mixedSobolevSq s (fun x v => χ x v * slabSol d t x v)) (𝓝[<] 1) (𝓝 ⊤) ∧
        ∀ t ∈ Ico (0 : ℝ) 1, mixedSobolevSq s (fun x v => χ x v * slabSol d t x v) < ⊤) ∧
      ∀ s : ℝ, 4 < s → mixedSobolevSq s (fun x v => χ x v * slabSol d 1 x v) = ⊤ := by
  obtain ⟨ε, hε, hε₁, hin⟩ :=
    loss_inputs_exists h_smooth h_continuous h_coeff h_C2 h_sign
  refine ⟨ε, hε, hε₁, fun d hd hds => ?_⟩
  have I := hin d hd hds
  refine ⟨fun U hU h0 α hα1 hα2 => ?_, fun χ hχ => ?_⟩
  · obtain ⟨c, hc, N₁, δ, hδ, hrate⟩ := loss_holder_rate I hd hU h0 (α := α) (by linarith) hα2.le
    obtain ⟨hlim, htop⟩ := loss_limit_of_rate (loss_holder_rate_tendsto hc hα1) hδ hrate
    refine ⟨hlim, fun t ht => ?_, htop⟩
    have h8 : ContDiff ℝ 8 (fun x => slabSol d t x 0) :=
      (I.smooth t ht).comp (contDiff_id.prodMk contDiff_const)
    exact loss_holderNorm_lt_top (h8.of_le (by norm_num)) (fun x k => I.periodic t x 0 k)
      (by linarith) hα2.le U
  · -- the rates for `4 < s ≤ 5`
    have h5 : ∀ s : ℝ, 4 < s → s ≤ 5 →
        Tendsto (fun t => mixedSobolevSq s (fun x v => χ x v * slabSol d t x v)) (𝓝[<] 1) (𝓝 ⊤) ∧
        mixedSobolevSq s (fun x v => χ x v * slabSol d 1 x v) = ⊤ := by
      intro s hs4 hs5
      obtain ⟨c, hc, N₁, δ, hδ, hrate⟩ := loss_sobolev_rate I hd hχ hs4 hs5
      exact loss_limit_of_rate (loss_sobolev_rate_tendsto hc hs4) hδ hrate
    obtain ⟨R, hR⟩ := hχ.support
    refine ⟨fun s hs4 hs8 => ⟨?_, fun t ht => ?_⟩, fun s hs4 => ?_⟩
    · refine tendsto_nhds_top_mono (h5 (min s 5) (lt_min hs4 (by norm_num))
        (min_le_right _ _)).1 (Eventually.of_forall fun t => ?_)
      exact loss_mixed_mono _ (min_le_left _ _)
    · have hsm : ContDiff ℝ 8 (fun z : Vel × Vel => χ z.1 z.2 * slabSol d t z.1 z.2) :=
        (hχ.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mul (I.smooth t ht)
      exact loss_mixed_lt_top hsm (fun x v k => by rw [hχ.periodic, I.periodic])
        (fun x v hv => by rw [hR x v hv, zero_mul]) hs8
    · exact top_unique ((h5 (min s 5) (lt_min hs4 (by norm_num)) (min_le_right _ _)).2 ▸
        loss_mixed_mono _ (min_le_left _ _))

end BoltzmannBlowup.Torus
