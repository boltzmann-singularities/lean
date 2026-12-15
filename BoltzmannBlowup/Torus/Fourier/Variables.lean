module

public import BoltzmannBlowup.Torus.Construction.Slab
public import BoltzmannBlowup.Torus.Statement

/-!
# Fourier variables on `𝕋³ × ℝ³` (§4.1, `sec:trace`)

Notation for §4 of *Finite-time singularities for the Boltzmann equation in
the periodic box*.

* `Kf k = K_k = 2πk` is the spatial frequency of the mode `k ∈ ℤ³`.
* `phi g k η = φ_k(η) = ∬ e^{-i(K_k·x+η·v)} g(x,v) dx dv`, in the paper's
  convention (no `2π` in the velocity frequency); it is the velocity
  Fourier transform of the spatial coefficient `xCoeff g k`. The squared
  Sobolev norms of `Torus/Statement.lean` use `phaseCoeff g k η = φ_k(2πη)`
  (`phaseCoeff_eq_phi`).
* `psi g k t ζ = φ_k(t, ζ + τK_k)` is the coefficient in the moving frame.
* `nk, Lk, Rk, bk, ck, dk, ek` are the sequences (4.2), `eq:sequences`.
* Instead of the envelope `Φ_k = sup_{0 ≤ t ≤ 2} |φ_k(t, ·+τK_k)|` we work with
  measurable majorants `Ψ k` of it (`Dominates`); the four estimates (4.3), `eq:four`, on
  a majorant are `MajorantBounds`, and `FourierBounds M g` asserts that some
  majorant of the coefficients of `g` satisfies them with constant `M`.
* `bobylevGain`, `bobylevLoss`, `bobylevRhs` are the gain and loss in Bobylev's formula
  (4.1), `eq:bob`, for a family of coefficients `F s p η`, and `bobylevMajorant` is the
  corresponding expression for majorants in the moving frame.
* `source g` is the time-integrated collision operator along free lines,
  `signedMap d` is the signed iteration (2.9), `eq:signed`, on the slab `[0,2]` and
  `fSignedIter d n` are its iterates from zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### The sequences (4.2) -/

/-- `n_k = ⟨k⟩`. -/
def nk (k : Lattice) : ℝ := bracket (lat k)

/-- `L_k = L(n_k) = log(e + n_k)`. -/
def Lk (k : Lattice) : ℝ := Real.log (Real.exp 1 + nk k)

/-- `R_k = n_k^{3/2} L_k^{-1/16}`, the velocity scale with `D(R_k) ≍ n_k`. -/
def Rk (k : Lattice) : ℝ := nk k ^ (3 / 2 : ℝ) * Lk k ^ (-(1 / 16 : ℝ))

/-- `b_k = B(n_k) = n_k^{-3} L_k^{-9/10}`. -/
def bk (k : Lattice) : ℝ := nk k ^ (-3 : ℝ) * Lk k ^ (-(9 / 10 : ℝ))

/-- `c_k = b_k / R_k`. -/
def ck (k : Lattice) : ℝ := bk k / Rk k

/-- `d_k = c_k / n_k = n_k^{-11/2} L_k^{-67/80}`. -/
def dk (k : Lattice) : ℝ := ck k / nk k

/-- `e_k = b_k / R_k^{3/2} = n_k^{-21/4} L_k^{-129/160}`. -/
def ek (k : Lattice) : ℝ := bk k / Rk k ^ (3 / 2 : ℝ)

/-- `n_k = ⟨k⟩ ≥ 1`. -/
theorem one_le_nk (k : Lattice) : 1 ≤ nk k := by
  unfold nk bracket
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg ‖lat k‖]

/-- `n_k` is positive. -/
theorem nk_pos (k : Lattice) : 0 < nk k := lt_of_lt_of_le one_pos (one_le_nk k)

/-- `L_k > 1`. -/
theorem one_lt_Lk (k : Lattice) : 1 < Lk k := by
  unfold Lk
  rw [Real.lt_log_iff_exp_lt (by have := nk_pos k; positivity)]
  have := nk_pos k
  linarith

/-- `L_k` is positive. -/
theorem Lk_pos (k : Lattice) : 0 < Lk k := lt_trans one_pos (one_lt_Lk k)

/-- `R_k` is positive. -/
theorem Rk_pos (k : Lattice) : 0 < Rk k := by
  have := nk_pos k; have := Lk_pos k
  unfold Rk; positivity

/-- `b_k` is positive. -/
theorem bk_pos (k : Lattice) : 0 < bk k := by
  have := nk_pos k; have := Lk_pos k
  unfold bk; positivity

/-- `c_k` is positive. -/
theorem ck_pos (k : Lattice) : 0 < ck k := div_pos (bk_pos k) (Rk_pos k)

/-- `d_k` is positive. -/
theorem dk_pos (k : Lattice) : 0 < dk k := div_pos (ck_pos k) (nk_pos k)

/-- `e_k` is positive. -/
theorem ek_pos (k : Lattice) : 0 < ek k := by
  have := Rk_pos k
  exact div_pos (bk_pos k) (by positivity)

/-! ### Fourier coefficients -/

/-- The spatial frequency `K_k = 2πk`. -/
def Kf (k : Lattice) : Vel := (2 * Real.pi) • lat k

/-- `φ_k(η) = ∬ e^{-i(K_k·x+η·v)} g(x,v) dx dv` over `𝕋³ × ℝ³`, computed as the
velocity Fourier transform of the spatial coefficient. -/
def phi (g : Vel → Vel → ℝ) (k : Lattice) (η : Vel) : ℂ :=
  ∫ v, Complex.exp (-((⟪η, v⟫ : ℝ) : ℂ) * Complex.I) * xCoeff g k v

/-- The phase coefficient of `Torus/Statement.lean` is `φ_k` at `2πη`. -/
theorem phaseCoeff_eq_phi (g : Vel → Vel → ℝ) (k : Lattice) (η : Vel) :
    phaseCoeff g k η = phi g k ((2 * Real.pi) • η) := by
  unfold phaseCoeff phi
  congr 1
  funext v
  rw [real_inner_smul_left]

/-- The coefficient family `(s, p, η) ↦ φ_p(s, η)` of a gas. -/
def coef (g : Gas) : ℝ → Lattice → Vel → ℂ := fun s p η => phi (g s) p η

/-- The coefficient in the moving frame, `ψ_k(t,ζ) = φ_k(t, ζ + τK_k)`. -/
def psi (g : Gas) (k : Lattice) (t : ℝ) (ζ : Vel) : ℂ := phi (g t) k (ζ + τ t • Kf k)

/-- Multiplication of a gas by a constant. -/
def scale (c : ℝ) (g : Gas) : Gas := fun t x v => c * g t x v

/-- The spatial coefficient is linear under multiplication by a constant. -/
theorem xCoeff_const_mul (c : ℝ) (g : Vel → Vel → ℝ) (k : Lattice) (v : Vel) :
    xCoeff (fun x v => c * g x v) k v = c * xCoeff g k v := by
  unfold xCoeff
  rw [← integral_const_mul]
  congr 1
  funext x
  push_cast
  ring

/-- The phase coefficient `φ_k` is linear under multiplication by a constant. -/
theorem phi_const_mul (c : ℝ) (g : Vel → Vel → ℝ) (k : Lattice) (η : Vel) :
    phi (fun x v => c * g x v) k η = c * phi g k η := by
  unfold phi
  rw [← integral_const_mul]
  congr 1
  funext v
  rw [xCoeff_const_mul]
  ring

/-- The moving-frame coefficient of `c g` is `c` times that of `g`. -/
theorem psi_scale (c : ℝ) (g : Gas) (k : Lattice) (t : ℝ) (ζ : Vel) :
    psi (scale c g) k t ζ = c * psi g k t ζ :=
  phi_const_mul c (g t) k _

/-- The coefficient `coef` of `c g` is `c` times that of `g`. -/
theorem coef_scale (c : ℝ) (g : Gas) (s : ℝ) (p : Lattice) (η : Vel) :
    coef (scale c g) s p η = c * coef g s p η :=
  phi_const_mul c (g s) p η

/-! ### Majorants and the four estimates (4.3) -/

/-- The four estimates (4.3) with constant `M` for a family of measurable
majorants `Ψ k` of the moving-frame envelopes `Φ_k`: the weighted supremum,
the integral on every affine line, and the `L¹` and `L²` norms. -/
structure MajorantBounds (M : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞) : Prop where
  /-- Measurability of every majorant. -/
  measurable : ∀ k, Measurable (Ψ k)
  /-- `Φ_k ≤ M b_k ⟨ζ⟩^{-6}`. -/
  sup : ∀ k ζ, Ψ k ζ ≤ ENNReal.ofReal (M * bk k * bracket ζ ^ (-6 : ℝ))
  /-- `∫_ℓ Φ_k dH¹ ≤ M c_k` on every affine line `ℓ = a + ℝu`. -/
  line : ∀ k (a u : Vel), ‖u‖ = 1 → ∫⁻ r : ℝ, Ψ k (a + r • u) ≤ ENNReal.ofReal (M * ck k)
  /-- `‖Φ_k‖₁ ≤ M d_k`. -/
  l1 : ∀ k, ∫⁻ ζ, Ψ k ζ ≤ ENNReal.ofReal (M * dk k)
  /-- `‖Φ_k‖₂ ≤ M e_k`. -/
  l2 : ∀ k, ∫⁻ ζ, Ψ k ζ ^ 2 ≤ ENNReal.ofReal (M * ek k) ^ 2

/-- Monotonicity of the four estimates in the constant. -/
theorem MajorantBounds.mono {M M' : ℝ} {Ψ : Lattice → Vel → ℝ≥0∞} (h : MajorantBounds M Ψ)
    (hMM : M ≤ M') : MajorantBounds M' Ψ where
  measurable := h.measurable
  sup k ζ := (h.sup k ζ).trans (ENNReal.ofReal_le_ofReal (by
    have := bk_pos k
    have : 0 ≤ bracket ζ ^ (-6 : ℝ) := by
      have := bracket_pos ζ
      positivity
    gcongr))
  line k a u hu := (h.line k a u hu).trans (ENNReal.ofReal_le_ofReal (by
    have := ck_pos k
    gcongr))
  l1 k := (h.l1 k).trans (ENNReal.ofReal_le_ofReal (by
    have := dk_pos k
    gcongr))
  l2 k := (h.l2 k).trans (by
    have := ek_pos k
    gcongr)

/-- The constant may be taken non-negative. -/
theorem MajorantBounds.nonneg {M : ℝ} {Ψ : Lattice → Vel → ℝ≥0∞} (h : MajorantBounds M Ψ) :
    MajorantBounds (max M 0) Ψ := h.mono (le_max_left _ _)

/-- `Ψ` majorises the moving-frame coefficients of the family `F` on `[0,2]`. -/
def Dominates (F : ℝ → Lattice → Vel → ℂ) (Ψ : Lattice → Vel → ℝ≥0∞) : Prop :=
  ∀ k, ∀ t ∈ Icc (0 : ℝ) 2, ∀ ζ, ‖F t k (ζ + τ t • Kf k)‖ₑ ≤ Ψ k ζ

/-- The four estimates (4.3) with constant `M` for the coefficients of `g`. -/
def FourierBounds (M : ℝ) (g : Gas) : Prop :=
  ∃ Ψ, MajorantBounds M Ψ ∧ Dominates (coef g) Ψ

/-! ### Bobylev's formula (4.1) -/

/-- The gain in (4.1): `∑_{p+j=k} ∫ φ_p(s,η⁺) φ_j(s,η⁻) dσ̄`, where
`η^± = postV η 0 σ, postW η 0 σ = (η ± |η|σ)/2`. -/
def bobylevGain (F : ℝ → Lattice → Vel → ℂ) (k : Lattice) (s : ℝ) (η : Vel) : ℂ :=
  ∑' p : Lattice, ∫ σ, F s p (postV η 0 σ.val) * F s (k - p) (postW η 0 σ.val) ∂scattering

/-- The loss in (4.1): `∑_{p+j=k} φ_p(s,η) φ_j(s,0)`. -/
def bobylevLoss (F : ℝ → Lattice → Vel → ℂ) (k : Lattice) (s : ℝ) (η : Vel) : ℂ :=
  ∑' p : Lattice, F s p η * F s (k - p) 0

/-- The right side of Bobylev's formula (4.1), without the amplitude. -/
def bobylevRhs (F : ℝ → Lattice → Vel → ℂ) (k : Lattice) (s : ℝ) (η : Vel) : ℂ :=
  bobylevGain F k s η - bobylevLoss F k s η

/-- The majorant of the right side of (4.1) at time `s` and frequency `η`
when the inputs are majorised by `Ψ` in the moving frame. -/
def bobylevMajorant (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice) (s : ℝ) (η : Vel) : ℝ≥0∞ :=
  ∑' p : Lattice, ((∫⁻ σ, Ψ p (postV η 0 σ.val - τ s • Kf p) *
      Ψ (k - p) (postW η 0 σ.val - τ s • Kf (k - p)) ∂scattering) +
    Ψ p (η - τ s • Kf p) * Ψ (k - p) (-(τ s • Kf (k - p))))

/-- The time integral over `[0,2]` of the majorant of the source at fixed
moving-frame frequency `ζ`. -/
def sourceMajorant (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice) (ζ : Vel) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) 2, bobylevMajorant Ψ k s (ζ + τ s • Kf k)

/-! ### The signed iteration (2.9) -/

/-- The time-integrated collision operator along the free line ending at
`(t,x,v)`: `∫₀ᵗ Q(g,g)(s, x-(t-s)v, v) ds`. -/
def source (g : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ s in Icc 0 t, collisionRhs κ g s (flight t s x v) v

/-- The signed map (2.9) on the slab `[0,2]`, extended by zero. -/
def signedMap (d : ℝ) (g : Gas) : Gas :=
  fun t x v => if t ∈ Icc (0 : ℝ) 2 then free d t x v + source g t x v else 0

/-- The signed iterates (2.9) from zero. -/
def fSignedIter (d : ℝ) (n : ℕ) : Gas := picard (signedMap d) n

/-- Borel periodic gases bounded by `C W` on the slab `[0,2]`. -/
structure SignedClass (C : ℝ) (g : Gas) : Prop where
  /-- Joint measurability. -/
  borel : BorelGas g
  /-- Periodicity in position. -/
  periodic : Periodic g
  /-- The weighted bound on the slab. -/
  bound : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, |g t x v| ≤ C * W t x v

end BoltzmannBlowup.Torus
