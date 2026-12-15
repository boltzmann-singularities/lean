module

public import BoltzmannBlowup.Torus.Global.Continuation
public import BoltzmannBlowup.Torus.Conservation.SlabMapContinuity
public import BoltzmannBlowup.Torus.Global.LocalGain
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local extension after time two

The local extension of §5.1 (`sec:global`). For `t ≥ 2` the signed time
`τ = 1 - t` satisfies `|τ| ≥ 1`, and the estimates `eq:plane` (2.4) and
`eq:gain` (2.6) hold with `K = 1` (`localSol_density_late`,
`localSol_gain_late`). The local problem on `[t₀, t₀ + 2l]` with datum
`f₀ ≤ A ε W(t₀)` is reduced to the abstract slab iteration of
`Construction.Iteration` on `[0,2]` by the scaling
`g(s,y,v) = l f(t₀ + l s, l y, v)` of `eq:boltz` (1.1). The scaling maps the
transported weight `W(t₀ + l s, l y, v)` to a line weight with constants `2 C`
(`localSolWeight_lineWeight`). The amplitude of the rescaled datum is `l A ε`,
which is small for small `l`. The weight estimates after time two are proved
in `Global.LocalWeight` and `Global.LocalGain`.

The unscaled fixed point `localSolution t₀ l f₀` is measurable, periodic,
positive and bounded by `2 A ε W`. It satisfies the mild equation on every
free line, the bound `|log f| ≲ V²`, the density bound and the profile bound.
Continuity, conservation, the entropy inequality, weighted continuity and the
Fourier bound are proved in separate files, and `local_cauchy_proof` collects
them.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-! ### The rescaled problem -/

/-- The transported weight of the rescaled problem: `W(t₀ + l s, l y, v)`. -/
def localSolWeight (t₀ l : ℝ) : Gas := fun s x v => W (t₀ + l * s) (l • x) v

/-- The rescaled datum `l f₀(l y, v)`. -/
def localSolDatum (l : ℝ) (f₀ : Vel → Vel → ℝ) : Vel → Vel → ℝ := fun x v => l * f₀ (l • x) v

/-- The Picard limit of the slab map with the rescaled datum. -/
def localSolScaled (l : ℝ) (f₀ : Vel → Vel → ℝ) : Gas := fun s x v =>
  limUnder atTop (fun n => picard (slabMap (localSolDatum l f₀)) n s x v)

/-- The local solution on `[t₀, t₀ + 2l]`, unscaled: `f(t,x,v) = l⁻¹ g((t-t₀)/l, x/l, v)`. -/
def localSolution (t₀ l : ℝ) (f₀ : Vel → Vel → ℝ) : Gas := fun t x v =>
  l⁻¹ * localSolScaled l f₀ ((t - t₀) / l) (l⁻¹ • x) v

/-- The rescaled weight is a line weight with constants `2 C`. -/
private theorem localSolWeight_lineWeight {Cd Cg t₀ l : ℝ} (ht₀ : 2 ≤ t₀) (hl : 0 < l)
    (hCd : 0 ≤ Cd) (hCg : 0 ≤ Cg)
    (hden : ∀ t : ℝ, 2 ≤ t → ∀ x : Vel, ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal Cd)
    (hgain : ∀ t : ℝ, 2 ≤ t → ∀ x v : Vel,
      ∫⁻ p, ENNReal.ofReal (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (Cg * P v)) :
    LineWeight (localSolWeight t₀ l) P (2 * Cd) (2 * Cg) := by
  have hge : ∀ s : ℝ, 0 ≤ s → 2 ≤ t₀ + l * s := fun s hs => by nlinarith
  refine ⟨?_, fun t x v => W_pos _ _ _, ?_,
    fun t x v => ⟨(P_pos v).le, le_add_of_nonneg_left (H_pos _ _ _).le⟩, ?_, ?_⟩
  · exact W_borel.comp (f := fun z : ℝ × Vel × Vel => (t₀ + l * z.1, l • z.2.1, z.2.2))
      (by fun_prop)
  · intro t s x v
    simp only [localSolWeight]
    rw [← W_transported (t₀ + l * t) (t₀ + l * s) (l • x) v]
    congr 1
    unfold flight; module
  · intro t ht x v
    calc ∫⁻ s in Icc 0 t, ∫⁻ w, ENNReal.ofReal (localSolWeight t₀ l s (flight t s x v) w)
        ≤ ∫⁻ s in Icc 0 t, ENNReal.ofReal Cd :=
          setLIntegral_mono' measurableSet_Icc (fun s hs => hden _ (hge s hs.1) _)
      _ = ENNReal.ofReal Cd * ENNReal.ofReal t := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero]
      _ ≤ ENNReal.ofReal (2 * Cd) := by
          rw [← ENNReal.ofReal_mul hCd]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [ht.2])
  · intro t ht x v
    have hP := (P_pos v).le
    calc ∫⁻ s in Icc 0 t, ∫⁻ p, ENNReal.ofReal
          (localSolWeight t₀ l s (flight t s x v) (postV v p.1 p.2.val) *
            localSolWeight t₀ l s (flight t s x v) (postW v p.1 p.2.val)) ∂collisionMeasure
        ≤ ∫⁻ s in Icc 0 t, ENNReal.ofReal (Cg * P v) :=
          setLIntegral_mono' measurableSet_Icc (fun s hs => hgain _ (hge s hs.1) _ _)
      _ = ENNReal.ofReal (Cg * P v) * ENNReal.ofReal t := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero]
      _ ≤ ENNReal.ofReal (2 * Cg * P v) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [ht.2, mul_nonneg hCg hP])

private theorem localSol_flight_add (t s : ℝ) (x v e : Vel) :
    flight t s (x + e) v = flight t s x v + e := by
  unfold flight; abel

/-- The slab map commutes with a translation in position which leaves the datum invariant. -/
theorem localSol_slabMap_translate {a : Vel → Vel → ℝ} {e : Vel} (ha : ∀ x v, a (x + e) v = a x v)
    {f : Gas} (hf : ∀ t x v, f t (x + e) v = f t x v) (t : ℝ) (x v : Vel) :
    slabMap a f t (x + e) v = slabMap a f t x v := by
  have hloss : ∀ s y w, loss κ f s (y + e) w = loss κ f s y w := fun s y w => by
    simp only [loss, hf]
  have hgain : ∀ s y w, gain κ f f s (y + e) w = gain κ f f s y w := fun s y w => by
    simp only [gain, gainTerm, hf]
  have hatt : ∀ u, attenuation κ f u t (x + e) v = attenuation κ f u t x v := fun u => by
    simp only [attenuation, localSol_flight_add, hloss]
  have hig : integratedGain κ f t (x + e) v = integratedGain κ f t x v := by
    simp only [integratedGain, hatt, localSol_flight_add, hgain]
  have hx : x + e - t • v = (x - t • v) + e := by abel
  simp only [slabMap, BoltzmannBlowup.positiveMap, hatt, hig, hx, ha]

/-- The amplitude `A` of local data is positive. -/
theorem LocalData.localSol_A_pos {d A M t₀ : ℝ} {f₀ : Vel → Vel → ℝ} (hd : 0 < d)
    (hf₀ : LocalData d A M t₀ f₀) : 0 < A := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : A * d * W t₀ 0 0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hd.le) (W_pos _ _ _).le
  linarith [hf₀.pos 0 0, hf₀.le_W 0 0]

/-- The hypotheses of the rescaled iteration. -/
structure LocalSolSetup (d A M Cd Cg t₀ l : ℝ) (f₀ : Vel → Vel → ℝ) : Prop where
  /-- Positive amplitude. -/
  hd : 0 < d
  /-- The initial time is at least two. -/
  ht₀ : 2 ≤ t₀
  /-- Positive scale. -/
  hl : 0 < l
  /-- Non-negative density constant. -/
  hCd : 0 ≤ Cd
  /-- Non-negative gain constant. -/
  hCg : 0 ≤ Cg
  /-- The density estimate after time two. -/
  hden : ∀ t : ℝ, 2 ≤ t → ∀ x : Vel, ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal Cd
  /-- The gain estimate after time two. -/
  hgain : ∀ t : ℝ, 2 ≤ t → ∀ x v : Vel,
      ∫⁻ p, ENNReal.ofReal (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (Cg * P v)
  /-- The local data. -/
  data : LocalData d A M t₀ f₀
  /-- Smallness of the rescaled amplitude `l A ε`. -/
  small : 16 * (l * A * d) * (2 * Cd + 2 * Cg + 1) ≤ 1

namespace LocalSolSetup

variable {d A M Cd Cg t₀ l : ℝ} {f₀ : Vel → Vel → ℝ}

/-- The rescaled weight is a line weight. -/
theorem lineWeight (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    LineWeight (localSolWeight t₀ l) P (2 * Cd) (2 * Cg) :=
  localSolWeight_lineWeight hs.ht₀ hs.hl hs.hCd hs.hCg hs.hden hs.hgain

/-- The rescaled amplitude is positive. -/
theorem amp_pos (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) : 0 < l * A * d := by
  have := hs.data.localSol_A_pos hs.hd
  have := hs.hl
  have := hs.hd
  positivity

/-- The rescaled datum is continuous. -/
theorem localSolDatum_continuous (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    Continuous (fun z : Vel × Vel => localSolDatum l f₀ z.1 z.2) :=
  continuous_const.mul (hs.data.continuous.comp
    ((continuous_fst.const_smul l).prodMk continuous_snd))

/-- The rescaled datum is bounded by the rescaled amplitude times the weight. -/
theorem localSolDatum_bound (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (x v : Vel) :
    0 ≤ localSolDatum l f₀ x v ∧ localSolDatum l f₀ x v ≤ (l * A * d) * localSolWeight t₀ l 0 x v := by
  simp only [localSolDatum, localSolWeight, mul_zero, add_zero]
  refine ⟨mul_nonneg hs.hl.le (hs.data.pos _ _).le, ?_⟩
  rw [mul_assoc l, mul_assoc l]
  exact mul_le_mul_of_nonneg_left ((hs.data.le_W _ _).trans_eq (by ring)) hs.hl.le

/-- The basic properties of the rescaled fixed point. -/
theorem scaled_spec (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    BorelGas (localSolScaled l f₀) ∧ slabMap (localSolDatum l f₀) (localSolScaled l f₀) = localSolScaled l f₀ ∧
    (∀ e : Vel, (∀ x v, f₀ (x + e) v = f₀ x v) →
      ∀ t x v, localSolScaled l f₀ t (x + l⁻¹ • e) v = localSolScaled l f₀ t x v) ∧
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      0 ≤ localSolScaled l f₀ t x v ∧ localSolScaled l f₀ t x v ≤ 2 * (l * A * d) * localSolWeight t₀ l t x v ∧
      Real.exp (-(2 * (l * A * d) * (2 * Cd))) * localSolDatum l f₀ (x - t • v) v ≤
        localSolScaled l f₀ t x v := by
  obtain ⟨f, hb, hfix, hlim, hbd⟩ := exists_slab_solution hs.lineWeight (by linarith [hs.hCd])
    (by linarith [hs.hCg]) hs.localSolDatum_continuous hs.localSolDatum_bound hs.amp_pos
    (by have := hs.small; linarith)
  have hf : localSolScaled l f₀ = f := by
    funext t x v
    exact (hlim t x v).limUnder_eq
  rw [hf]
  refine ⟨hb, hfix, ?_, fun t ht x v => ?_⟩
  · intro e he
    have hae : ∀ x v, localSolDatum l f₀ (x + l⁻¹ • e) v = localSolDatum l f₀ x v := fun x v => by
      simp only [localSolDatum, smul_add, smul_inv_smul₀ hs.hl.ne', he]
    have hper (n : ℕ) : ∀ t x v, picard (slabMap (localSolDatum l f₀)) n t (x + l⁻¹ • e) v =
        picard (slabMap (localSolDatum l f₀)) n t x v := by
      induction n with
      | zero => intro t x v; rfl
      | succ n ih => exact localSol_slabMap_translate hae ih
    intro t x v
    have h := hlim t (x + l⁻¹ • e) v
    have hfun : (fun n => picard (slabMap (localSolDatum l f₀)) n t (x + l⁻¹ • e) v) =
        fun n => picard (slabMap (localSolDatum l f₀)) n t x v := funext fun n => hper n t x v
    rw [hfun] at h
    exact tendsto_nhds_unique h (hlim t x v)
  · obtain ⟨h0, h1, h2, -⟩ := hbd t ht x v
    exact ⟨h0, h1, h2⟩

end LocalSolSetup

/-! ### Scaling identities -/

/-- The gain is quadratic. -/
theorem localSol_gain_smul (c : ℝ) (φ : Vel → ℝ) (v : Vel) :
    ∫ p, gainTerm κ (fun w => c * φ w) (fun w => c * φ w) v p ∂collisionMeasure =
      c * c * ∫ p, gainTerm κ φ φ v p ∂collisionMeasure := by
  rw [← integral_const_mul]
  congr 1
  funext p
  simp only [gainTerm_kappa]
  ring

/-- The right side of (1.1) for the unscaled solution. -/
private theorem localSolSol_rhs (t₀ l : ℝ) (f₀ : Vel → Vel → ℝ) (t : ℝ) (x v : Vel) :
    collisionRhs κ (localSolution t₀ l f₀) t x v =
      l⁻¹ * l⁻¹ * collisionRhs κ (localSolScaled l f₀) ((t - t₀) / l) (l⁻¹ • x) v := by
  have hg : gain κ (localSolution t₀ l f₀) (localSolution t₀ l f₀) t x v =
      l⁻¹ * l⁻¹ * gain κ (localSolScaled l f₀) (localSolScaled l f₀) ((t - t₀) / l) (l⁻¹ • x) v :=
    localSol_gain_smul _ _ _
  have hl : loss κ (localSolution t₀ l f₀) t x v =
      l⁻¹ * loss κ (localSolScaled l f₀) ((t - t₀) / l) (l⁻¹ • x) v := by
    simp only [loss_kappa]
    exact integral_const_mul _ _
  unfold collisionRhs
  rw [hg, hl]
  simp only [localSolution]
  ring

/-! ### Integrability -/

private theorem localSol_integrable_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ ψ : α → ℝ} (hφ : Measurable φ) (h0 : ∀ a, 0 ≤ φ a) (hle : ∀ a, φ a ≤ ψ a) {C : ℝ}
    (hψ : ∫⁻ a, ENNReal.ofReal (ψ a) ∂μ ≤ ENNReal.ofReal C) :
    Integrable φ μ ∧ ∫⁻ a, ENNReal.ofReal (φ a) ∂μ ≤ ENNReal.ofReal C := by
  have hb : ∫⁻ a, ENNReal.ofReal (φ a) ∂μ ≤ ENNReal.ofReal C :=
    (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hle a)).trans hψ
  refine ⟨⟨hφ.aestronglyMeasurable, ?_⟩, hb⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
  exact hb.trans_lt ENNReal.ofReal_lt_top

private theorem localSol_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : α → ℝ}
    (hφ : AEStronglyMeasurable φ μ) (h0 : ∀ a, 0 ≤ φ a) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∫⁻ a, ENNReal.ofReal (φ a) ∂μ ≤ ENNReal.ofReal C) : |∫ a, φ a ∂μ| ≤ C := by
  rw [abs_of_nonneg (integral_nonneg h0),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hφ]
  exact ENNReal.toReal_le_of_le_ofReal hC hb

/-- Velocity integrals of a slice dominated by `c W` after time two. -/
theorem localSol_slice_bounds {Cd Cg : ℝ}
    (hden : ∀ t : ℝ, 2 ≤ t → ∀ x : Vel, ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal Cd)
    (hgain : ∀ t : ℝ, 2 ≤ t → ∀ x v : Vel,
      ∫⁻ p, ENNReal.ofReal (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (Cg * P v))
    {φ : Vel → ℝ} (hφ : Measurable φ) {c t : ℝ} (hc : 0 ≤ c) (ht : 2 ≤ t) {x : Vel}
    (hb : ∀ u, 0 ≤ φ u ∧ φ u ≤ c * W t x u) (v : Vel) :
    (Integrable φ ∧ ∫⁻ w, ENNReal.ofReal (φ w) ≤ ENNReal.ofReal (c * Cd)) ∧
    Integrable (gainTerm κ φ φ v) collisionMeasure ∧
    ∫⁻ p, ENNReal.ofReal (gainTerm κ φ φ v p) ∂collisionMeasure ≤
      ENNReal.ofReal (c * c * (Cg * P v)) := by
  have hW1 : ∫⁻ w, ENNReal.ofReal (c * W t x w) ≤ ENNReal.ofReal (c * Cd) := by
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr; exact hden t ht x
  have hW2 : ∫⁻ p, ENNReal.ofReal (c * c * (W t x (postV v p.1 p.2.val) *
      W t x (postW v p.1 p.2.val))) ∂collisionMeasure ≤ ENNReal.ofReal (c * c * (Cg * P v)) := by
    simp_rw [ENNReal.ofReal_mul (mul_nonneg hc hc)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr; exact hgain t ht x v
  have hm : Measurable (gainTerm κ φ φ v) := by
    have : gainTerm κ φ φ v = fun p : CollisionSpace =>
        φ (postV v p.1 p.2.val) * φ (postW v p.1 p.2.val) := funext fun p => gainTerm_kappa _ _ _ _
    rw [this]
    exact (hφ.comp (by unfold postV; fun_prop)).mul (hφ.comp (by unfold postW; fun_prop))
  have h0 : ∀ p, 0 ≤ gainTerm κ φ φ v p := fun p => by
    rw [gainTerm_kappa]; exact mul_nonneg (hb _).1 (hb _).1
  have hle : ∀ p : CollisionSpace, gainTerm κ φ φ v p ≤
      c * c * (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val)) := fun p => by
    rw [gainTerm_kappa]
    have h₁ := hb (postV v p.1 p.2.val)
    have h₂ := hb (postW v p.1 p.2.val)
    calc _ ≤ (c * W t x (postV v p.1 p.2.val)) * (c * W t x (postW v p.1 p.2.val)) :=
          mul_le_mul h₁.2 h₂.2 h₂.1 (mul_nonneg hc (W_pos _ _ _).le)
      _ = _ := by ring
  have hg := localSol_integrable_of_le hm h0 hle hW2
  exact ⟨localSol_integrable_of_le hφ (fun u => (hb u).1) (fun u => (hb u).2) hW1, hg.1, hg.2⟩

/-- A Borel density dominated by `c W` after time two which satisfies the integrated
equation on a line is a mild line, with all integrability conditions. -/
private theorem localSol_mildLineFrom {L : Gas} (hb : BorelGas L) {t₀ T c Cd Cg : ℝ} (hc : 0 ≤ c)
    (hCd : 0 ≤ Cd) (hCg : 0 ≤ Cg) (ht₀ : 2 ≤ t₀)
    (hden : ∀ t : ℝ, 2 ≤ t → ∀ x : Vel, ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal Cd)
    (hgain : ∀ t : ℝ, 2 ≤ t → ∀ x v : Vel,
      ∫⁻ p, ENNReal.ofReal (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (Cg * P v))
    (hbd : ∀ t ∈ Icc t₀ T, ∀ x v, 0 ≤ L t x v ∧ L t x v ≤ c * W t x v) (z : Vel × Vel)
    (heq : ∀ t ∈ Icc t₀ T, L t (z.1 + t • z.2) z.2 =
      L t₀ (z.1 + t₀ • z.2) z.2 + ∫ s in Icc t₀ t, collisionRhs κ L s (z.1 + s • z.2) z.2) :
    MildLineFrom t₀ T L z := by
  obtain ⟨Cw, hCw, hWb⟩ := W_bounded
  have hge : ∀ s ∈ Icc t₀ T, 2 ≤ s := fun s hs' => ht₀.trans hs'.1
  have hslice : ∀ s y, Measurable (fun w => L s y w) := fun s y =>
    hb.comp (show Measurable (fun w : Vel => (s, y, w)) by fun_prop)
  have hsb : ∀ s ∈ Icc t₀ T, ∀ y v,
      (Integrable (fun w => L s y w) ∧
        ∫⁻ w, ENNReal.ofReal (L s y w) ≤ ENNReal.ofReal (c * Cd)) ∧
      Integrable (gainTerm κ (L s y) (L s y) v) collisionMeasure ∧
      ∫⁻ p, ENNReal.ofReal (gainTerm κ (L s y) (L s y) v p)
        ∂collisionMeasure ≤ ENNReal.ofReal (c * c * (Cg * P v)) :=
    fun s hs' y v => localSol_slice_bounds hden hgain (hslice s y) hc (hge s hs')
      (fun u => hbd s hs' y u) v
  have hfin : volume (Icc t₀ T) ≠ ⊤ := measure_Icc_lt_top.ne
  refine ⟨?_, ?_, ?_, heq⟩
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs' => ?_
    obtain ⟨⟨h1, -⟩, h2, -⟩ := hsb s hs' (z.1 + s • z.2) z.2
    exact ⟨h2, h1⟩
  · refine Measure.integrableOn_of_bounded hfin ((gain_measurable κ hb hb).comp
      (show Measurable fun s : ℝ => (s, z.1 + s • z.2, z.2) by fun_prop)).aestronglyMeasurable
      (M := c * c * (Cg * P z.2)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs' => ?_
    obtain ⟨-, h2, h3⟩ := hsb s hs' (z.1 + s • z.2) z.2
    have h0 : ∀ p, 0 ≤ gainTerm κ (L s (z.1 + s • z.2)) (L s (z.1 + s • z.2)) z.2 p :=
      fun p => by
        rw [gainTerm_kappa]
        exact mul_nonneg (hbd s hs' _ _).1 (hbd s hs' _ _).1
    rw [Real.norm_eq_abs]
    exact localSol_integral_le h2.1 h0 (by have := P_pos z.2; positivity) h3
  · refine Measure.integrableOn_of_bounded hfin ((hb.comp
      (show Measurable fun s : ℝ => (s, z.1 + s • z.2, z.2) by fun_prop)).mul
      ((loss_measurable κ hb).comp
      (show Measurable fun s : ℝ => (s, z.1 + s • z.2, z.2) by fun_prop))).aestronglyMeasurable
      (M := c * Cw * (c * Cd)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs' => ?_
    obtain ⟨⟨-, h1'⟩, -, -⟩ := hsb s hs' (z.1 + s • z.2) z.2
    have hlo : |loss κ L s (z.1 + s • z.2) z.2| ≤ c * Cd := by
      rw [loss_kappa]
      exact localSol_integral_le (hslice _ _).aestronglyMeasurable (fun w => (hbd s hs' _ w).1) (by positivity) h1'
    have hf := hbd s hs' (z.1 + s • z.2) z.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf.1]
    exact mul_le_mul (hf.2.trans (mul_le_mul_of_nonneg_left (hWb _ _ _) hc)) hlo
      (abs_nonneg _) (by positivity)

/-! ### Properties of the unscaled solution -/

namespace LocalSolSetup

variable {d A M Cd Cg t₀ l : ℝ} {f₀ : Vel → Vel → ℝ}

private theorem time_mem (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) {t : ℝ}
    (ht : t ∈ Icc t₀ (t₀ + 2 * l)) : (t - t₀) / l ∈ Icc (0 : ℝ) 2 :=
  ⟨div_nonneg (by linarith [ht.1]) hs.hl.le,
    (div_le_iff₀ hs.hl).mpr (by linarith [ht.2])⟩

private theorem time_eq (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (t : ℝ) :
    t₀ + l * ((t - t₀) / l) = t := by
  field_simp [hs.hl.ne']; ring

/-- Joint measurability of the local solution. -/
theorem borel (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) : BorelGas (localSolution t₀ l f₀) := by
  have hb := hs.scaled_spec.1
  unfold BorelGas localSolution
  exact measurable_const.mul (hb.comp (f := fun z : ℝ × Vel × Vel =>
    ((z.1 - t₀) / l, l⁻¹ • z.2.1, z.2.2)) (by fun_prop))

/-- Periodicity of the local solution. -/
theorem periodic (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) : Periodic (localSolution t₀ l f₀) := by
  intro t x v k
  simp only [localSolution, smul_add]
  rw [hs.scaled_spec.2.2.1 (lat k) (fun x v => hs.data.periodic x v k)]

/-- The pointwise bounds of the local solution. -/
theorem bounds (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + 2 * l))
    (x v : Vel) :
    0 ≤ localSolution t₀ l f₀ t x v ∧ localSolution t₀ l f₀ t x v ≤ 2 * A * d * W t x v ∧
      Real.exp (-(2 * (l * A * d) * (2 * Cd))) * f₀ (x - (t - t₀) • v) v ≤
        localSolution t₀ l f₀ t x v := by
  obtain ⟨h0, h1, h2⟩ := hs.scaled_spec.2.2.2 _ (hs.time_mem ht) (l⁻¹ • x) v
  have hl := hs.hl
  have hli : 0 < l⁻¹ := inv_pos.mpr hl
  simp only [localSolution]
  refine ⟨mul_nonneg hli.le h0, ?_, ?_⟩
  · have h1' := mul_le_mul_of_nonneg_left h1 hli.le
    refine h1'.trans_eq ?_
    simp only [localSolWeight, hs.time_eq, smul_inv_smul₀ hl.ne']
    field_simp
  · have h2' := mul_le_mul_of_nonneg_left h2 hli.le
    refine le_trans (le_of_eq ?_) h2'
    simp only [localSolDatum]
    have hx : l • (l⁻¹ • x - ((t - t₀) / l) • v) = x - (t - t₀) • v := by
      rw [smul_sub, smul_inv_smul₀ hl.ne', smul_smul, mul_div_cancel₀ _ hl.ne']
    rw [hx]
    field_simp

/-- Strict positivity of the local solution. -/
theorem pos (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + 2 * l))
    (x v : Vel) : 0 < localSolution t₀ l f₀ t x v :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hs.data.pos _ _)) (hs.bounds ht x v).2.2

/-- The mild equation of the rescaled solution on every line. -/
theorem scaled_line (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (y v : Vel) :
    ∀ σ ∈ Icc (0 : ℝ) 2, localSolScaled l f₀ σ (y + σ • v) v =
      localSolDatum l f₀ y v + ∫ s in Icc 0 σ, collisionRhs κ (localSolScaled l f₀) s (y + s • v) v := by
  obtain ⟨hb, hfix, -, hbd⟩ := hs.scaled_spec
  exact (slab_mild_line hs.lineWeight hs.localSolDatum_continuous hs.localSolDatum_bound hs.amp_pos hb hfix
    (fun t ht x v => ⟨(hbd t ht x v).1, (hbd t ht x v).2.1⟩) y v).2.2.2

/-- The initial value of the local solution. -/
theorem init (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (x v : Vel) : localSolution t₀ l f₀ t₀ x v = f₀ x v := by
  have h := hs.scaled_line (l⁻¹ • x) v 0 ⟨le_rfl, by norm_num⟩
  have hz : volume.restrict (Icc (0 : ℝ) 0) = 0 :=
    Measure.restrict_eq_zero.mpr (by rw [Icc_self]; exact Real.volume_singleton)
  rw [hz, integral_zero_measure, add_zero, zero_smul, add_zero] at h
  simp only [localSolution, sub_self, zero_div, h, localSolDatum, smul_inv_smul₀ hs.hl.ne']
  field_simp [hs.hl.ne']

/-- The time change in the integrated equation. -/
private theorem integral_rescale {Φ : ℝ → ℝ} {t₀ l t : ℝ} (hl : 0 < l) (ht : t₀ ≤ t) :
    ∫ s in Icc t₀ t, Φ ((s - t₀) / l) = l * ∫ σ in Icc 0 ((t - t₀) / l), Φ σ := by
  have hσ : 0 ≤ (t - t₀) / l := div_nonneg (by linarith) hl.le
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le hσ]
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_div_sub Φ hl.ne', sub_self, smul_eq_mul]

/-- The mild equation of the local solution on every line. -/
private theorem line_equation (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (z : Vel × Vel) :
    ∀ t ∈ Icc t₀ (t₀ + 2 * l), localSolution t₀ l f₀ t (z.1 + t • z.2) z.2 =
      localSolution t₀ l f₀ t₀ (z.1 + t₀ • z.2) z.2 +
        ∫ s in Icc t₀ t, collisionRhs κ (localSolution t₀ l f₀) s (z.1 + s • z.2) z.2 := by
  intro t ht
  have hl := hs.hl
  set y := l⁻¹ • (z.1 + t₀ • z.2) with hy
  have hpos (s : ℝ) : l⁻¹ • (z.1 + s • z.2) = y + ((s - t₀) / l) • z.2 := by
    rw [hy]; module
  have h := hs.scaled_line y z.2 _ (hs.time_mem ht)
  rw [hs.init]
  have hI : ∫ s in Icc t₀ t, collisionRhs κ (localSolution t₀ l f₀) s (z.1 + s • z.2) z.2 =
      l⁻¹ * l⁻¹ * (l * ∫ σ in Icc 0 ((t - t₀) / l),
        collisionRhs κ (localSolScaled l f₀) σ (y + σ • z.2) z.2) := by
    simp_rw [localSolSol_rhs, hpos]
    rw [integral_const_mul, integral_rescale (Φ := fun σ =>
      collisionRhs κ (localSolScaled l f₀) σ (y + σ • z.2) z.2) hl ht.1]
  rw [hI]
  simp only [localSolution]
  rw [hpos, h]
  simp only [localSolDatum, hy, smul_inv_smul₀ hl.ne']
  field_simp

/-- The local solution is a mild solution on every free line. -/
theorem lines (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (z : Vel × Vel) :
    MildLineFrom t₀ (t₀ + 2 * l) (localSolution t₀ l f₀) z :=
  localSol_mildLineFrom hs.borel (c := 2 * A * d)
    (by have := hs.data.localSol_A_pos hs.hd; have := hs.hd; positivity) hs.hCd hs.hCg hs.ht₀
    hs.hden hs.hgain (fun t ht x v => ⟨(hs.bounds ht x v).1, (hs.bounds ht x v).2.1⟩) z
    (hs.line_equation z)

end LocalSolSetup

/-! ### Generic consequences of the pointwise bounds -/

private theorem localSol_one_le_bracket (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem localSol_bracket_sq (v : Vel) : bracket v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The radial weight is dominated by the profile: `P ≤ 12 B`. -/
private theorem localSol_P_le_B (v : Vel) : P v ≤ 12 * B v := by
  have hV : 1 ≤ bracket v := localSol_one_le_bracket v
  set L := Real.log (Real.exp 1 + bracket v) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    linarith [bracket_pos v]
  have hlog : L ≤ 12 * bracket v ^ (1 / 6 : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := Real.exp 1 + bracket v) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 6)
    have h2 : Real.exp 1 + bracket v ≤ 4 * bracket v := by
      linarith [Real.exp_one_lt_three]
    have h3 : (Real.exp 1 + bracket v) ^ (1 / 6 : ℝ) ≤ (4 * bracket v) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : (4 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      rw [show (2 : ℝ) = ((2 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) by
        rw [← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h3
    have h5 : 0 ≤ bracket v ^ (1 / 6 : ℝ) := by positivity
    calc L ≤ (Real.exp 1 + bracket v) ^ (1 / 6 : ℝ) / (1 / 6) := h1
      _ ≤ 4 ^ (1 / 6 : ℝ) * bracket v ^ (1 / 6 : ℝ) / (1 / 6) := by gcongr
      _ ≤ 12 * bracket v ^ (1 / 6 : ℝ) := by
        rw [div_eq_mul_inv]; norm_num; nlinarith
  have hL9 : L ^ (9 / 10 : ℝ) ≤ L := by
    calc L ^ (9 / 10 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  have hb := bracket_pos v
  have hP : P v = bracket v ^ (-3 : ℝ) * (bracket v ^ (1 / 6 : ℝ))⁻¹ := by
    rw [P, δ, ← Real.rpow_neg hb.le, ← Real.rpow_add hb]; norm_num
  have hB : B v = bracket v ^ (-3 : ℝ) * (L ^ (9 / 10 : ℝ))⁻¹ := by
    rw [B, profile, degree, Real.rpow_neg hb.le]
    simp [Kernel.constant, hLdef]
    ring
  rw [hP, hB]
  have h6 : 0 < bracket v ^ (1 / 6 : ℝ) := by positivity
  have h7 : 0 < L ^ (9 / 10 : ℝ) := by positivity
  have h8 : 0 < bracket v ^ (-3 : ℝ) := by positivity
  rw [← mul_assoc, mul_comm 12, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h8.le
  rw [inv_le_comm₀ h6 (by positivity), mul_inv, inv_inv]
  have := hL9.trans hlog
  linarith

/-- The weight is dominated by the profile. -/
private theorem localSol_W_le_B : ∃ C : ℝ, 0 < C ∧ ∀ t x v, W t x v ≤ C * B v := by
  obtain ⟨C, hC, hH⟩ := H_le
  exact ⟨C + 12, by positivity, fun t x v => by
    have := hH t x v; have := localSol_P_le_B v; unfold W; linarith⟩

/-- The density of a slice dominated by `c W` after time two. -/
theorem localSol_density_of_le {L : Gas} (hb : BorelGas L) {c Cd t : ℝ} (hc : 0 ≤ c) (hCd : 0 ≤ Cd)
    (ht : 2 ≤ t)
    (hden : ∀ t : ℝ, 2 ≤ t → ∀ x : Vel, ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal Cd)
    (x : Vel) (hbd : ∀ v, 0 ≤ L t x v ∧ L t x v ≤ c * W t x v) :
    ρ L t x ≤ c * Cd ∧ ∫⁻ w, ENNReal.ofReal (L t x w) ≤ ENNReal.ofReal (c * Cd) := by
  have hsl : Measurable (fun w => L t x w) :=
    hb.comp (show Measurable (fun w : Vel => (t, x, w)) by fun_prop)
  have hl : ∫⁻ w, ENNReal.ofReal (L t x w) ≤ ENNReal.ofReal (c * Cd) := by
    calc ∫⁻ w, ENNReal.ofReal (L t x w) ≤ ∫⁻ w, ENNReal.ofReal c * ENNReal.ofReal (W t x w) :=
          lintegral_mono fun w => by
            rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (hbd w).2
      _ ≤ ENNReal.ofReal (c * Cd) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc]
          gcongr; exact hden t ht x
  exact ⟨(le_abs_self _).trans (localSol_integral_le hsl.aestronglyMeasurable (fun w => (hbd w).1)
    (by positivity) hl), hl⟩

/-- Absolute convergence of the entropy from conservation and `|log f| ≲ V²`. -/
theorem localSol_entropy_integrable {L : Gas} (hb : BorelGas L) {d t C : ℝ} (hcons : Conserved d L t)
    (hnn : ∀ x v, 0 ≤ L t x v) (hlog : ∀ x v, |Real.log (L t x v)| ≤ C * bracket v ^ 2) :
    Integrable (fun z : Vel × Vel => L t z.1 z.2 * Real.log (L t z.1 z.2)) phase := by
  have hm : Measurable (fun z : Vel × Vel => L t z.1 z.2) :=
    hb.comp (show Measurable fun z : Vel × Vel => (t, z.1, z.2) by fun_prop)
  have h1 := hcons.1.1
  have h2 := hcons.2.2.1
  refine ((h1.add h2).const_mul C).mono' (hm.mul (Real.measurable_log.comp hm)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn _ _)]
  have := mul_le_mul_of_nonneg_left (hlog z.1 z.2) (hnn z.1 z.2)
  rw [localSol_bracket_sq] at this
  show L t z.1 z.2 * |Real.log (L t z.1 z.2)| ≤ C * (1 * L t z.1 z.2 + ‖z.2‖ ^ 2 * L t z.1 z.2)
  calc _ ≤ _ := this
    _ = _ := by ring


private theorem localSol_abs_sub_eq (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg] <;> linarith

/-- Scheffé's lemma for (1.1): joint continuity, positivity and conservation of mass and
energy give continuity in `L¹(V² dx dv)`. -/
theorem localSol_scheffe {L : Gas} {d a b : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × Vel × Vel => L p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hcons : ∀ t ∈ Icc a b, Conserved d L t) (hnn : ∀ t ∈ Icc a b, ∀ x v, 0 ≤ L t x v) :
    ∀ s₀ ∈ Icc a b, Tendsto (fun t => ∫ z, bracket z.2 ^ 2 *
      |L t z.1 z.2 - L s₀ z.1 z.2| ∂phase) (𝓝[Icc a b] s₀) (𝓝 0) := by
  intro s₀ hs₀
  set G : ℝ → Vel × Vel → ℝ := fun t z => bracket z.2 ^ 2 * L t z.1 z.2 with hG
  have hGeq : ∀ t z, G t z = 1 * L t z.1 z.2 + ‖z.2‖ ^ 2 * L t z.1 z.2 := fun t z => by
    simp only [hG, localSol_bracket_sq]; ring
  have hGi : ∀ t ∈ Icc a b, Integrable (G t) phase := fun t ht => by
    have h := (hcons t ht).1.1.add (hcons t ht).2.2.1
    exact h.congr (ae_of_all _ fun z => (hGeq t z).symm)
  have hGint : ∀ t ∈ Icc a b, ∫ z, G t z ∂phase = ∫ z, G s₀ z ∂phase := fun t ht => by
    have e : ∀ u ∈ Icc a b, ∫ z, G u z ∂phase = (∫ z, (fun _ => (1 : ℝ)) z.2 * datum d z.1 z.2 ∂phase) +
        ∫ z, (fun v : Vel => ‖v‖ ^ 2) z.2 * datum d z.1 z.2 ∂phase := fun u hu => by
      rw [← (hcons u hu).1.2, ← (hcons u hu).2.2.2, ← integral_add (hcons u hu).1.1
        (hcons u hu).2.2.1]
      exact integral_congr_ae (ae_of_all _ fun z => hGeq u z)
    rw [e t ht, e s₀ hs₀]
  have hGnn : ∀ t ∈ Icc a b, ∀ z, 0 ≤ G t z := fun t ht z =>
    mul_nonneg (sq_nonneg _) (hnn t ht _ _)
  have hmem : ∀ᶠ t in 𝓝[Icc a b] s₀, t ∈ Icc a b := self_mem_nhdsWithin
  -- pointwise convergence
  have hpt : ∀ z : Vel × Vel, Tendsto (fun t => G t z) (𝓝[Icc a b] s₀) (𝓝 (G s₀ z)) := by
    intro z
    have hc : ContinuousWithinAt (fun p : ℝ × Vel × Vel => L p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ)
        (s₀, z.1, z.2) := hcont _ ⟨hs₀, mem_univ _⟩
    have h2 : Tendsto (fun t => L t z.1 z.2) (𝓝[Icc a b] s₀) (𝓝 (L s₀ z.1 z.2)) := by
      have := hc.comp (f := fun t : ℝ => (t, z.1, z.2))
        ((continuous_id.prodMk continuous_const).continuousWithinAt)
        (fun t ht => ⟨ht, mem_univ _⟩)
      exact this
    exact h2.const_mul _
  -- dominated convergence for the minimum
  have hmin : Tendsto (fun t => ∫ z, min (G t z) (G s₀ z) ∂phase) (𝓝[Icc a b] s₀)
      (𝓝 (∫ z, min (G s₀ z) (G s₀ z) ∂phase)) := by
    refine tendsto_integral_filter_of_dominated_convergence (G s₀) ?_ ?_ (hGi s₀ hs₀) ?_
    · filter_upwards [hmem] with t ht
      exact continuous_min.comp_aestronglyMeasurable
        ((hGi t ht).aestronglyMeasurable.prodMk (hGi s₀ hs₀).aestronglyMeasurable)
    · filter_upwards [hmem] with t ht
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hGnn t ht z) (hGnn s₀ hs₀ z))]
      exact min_le_right _ _
    · exact ae_of_all _ fun z => (hpt z).min tendsto_const_nhds
  simp only [min_self] at hmin
  have hlim : Tendsto (fun t => ∫ z, G t z ∂phase + ∫ z, G s₀ z ∂phase -
      2 * ∫ z, min (G t z) (G s₀ z) ∂phase) (𝓝[Icc a b] s₀) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := ∫ z, G s₀ z ∂phase + ∫ z, G s₀ z ∂phase)).sub
      (hmin.const_mul 2))
    rw [show ∫ z, G s₀ z ∂phase + ∫ z, G s₀ z ∂phase - 2 * ∫ z, G s₀ z ∂phase = 0 by ring] at h
    refine h.congr' ?_
    filter_upwards [hmem] with t ht
    rw [hGint t ht]
  refine hlim.congr' ?_
  filter_upwards [hmem] with t ht
  have hmi : Integrable (fun z => min (G t z) (G s₀ z)) phase :=
    (hGi s₀ hs₀).mono' (continuous_min.comp_aestronglyMeasurable
      ((hGi t ht).aestronglyMeasurable.prodMk (hGi s₀ hs₀).aestronglyMeasurable))
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hGnn t ht z) (hGnn s₀ hs₀ z))]
        exact min_le_right _ _)
  rw [← integral_add (hGi t ht) (hGi s₀ hs₀), ← integral_const_mul,
    ← integral_sub (f := fun z => G t z + G s₀ z) ((hGi t ht).add (hGi s₀ hs₀))
      (hmi.const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← localSol_abs_sub_eq, hG]
  simp only
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]

namespace LocalSolSetup

variable {d A M Cd Cg t₀ l : ℝ} {f₀ : Vel → Vel → ℝ}

/-- `|log f| ≲ V²` for the local solution, from the transported lower bound and `f ≤ 2AεW`. -/
theorem log_bound (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) : ∃ C : ℝ, ∀ t ∈ Icc t₀ (t₀ + 2 * l),
    ∀ x v, |Real.log (localSolution t₀ l f₀ t x v)| ≤ C * bracket v ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := hs.data.log_bound
  obtain ⟨Cw, hCw, hWb⟩ := W_bounded
  have hA := hs.data.localSol_A_pos hs.hd
  have hl := hs.hl
  have hd := hs.hd
  have hCd := hs.hCd
  set c₁ := 2 * (l * A * d) * (2 * Cd) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set U := 2 * A * d * Cw with hU
  have hU0 : 0 < U := by positivity
  have hC0 : 0 ≤ C₀ := by
    have h := hC₀ 0 0
    have hb0 : bracket (0 : Vel) ^ 2 = 1 := by rw [localSol_bracket_sq]; simp
    rw [hb0, mul_one] at h
    exact (abs_nonneg _).trans h
  refine ⟨c₁ + C₀ + |Real.log U|, fun t ht x v => ?_⟩
  have hV : 1 ≤ bracket v ^ 2 := one_le_pow₀ (localSol_one_le_bracket v)
  obtain ⟨-, h1, h2⟩ := hs.bounds ht x v
  have hpos := hs.pos ht x v
  have hf₀pos := hs.data.pos (x - (t - t₀) • v) v
  have hlow : -(c₁ + C₀ * bracket v ^ 2) ≤ Real.log (localSolution t₀ l f₀ t x v) := by
    have h3 := Real.log_le_log (mul_pos (Real.exp_pos _) hf₀pos) h2
    rw [Real.log_mul (Real.exp_pos _).ne' hf₀pos.ne', Real.log_exp] at h3
    have h4 := hC₀ (x - (t - t₀) • v) v
    have h5 := neg_abs_le (Real.log (f₀ (x - (t - t₀) • v) v))
    linarith
  have hup : Real.log (localSolution t₀ l f₀ t x v) ≤ |Real.log U| :=
    (Real.log_le_log hpos (h1.trans (mul_le_mul_of_nonneg_left (hWb _ _ _)
      (by positivity)))).trans (le_abs_self _)
  have hlU := abs_nonneg (Real.log U)
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- The density bound for the local solution. -/
theorem density (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) : ∃ Mρ : ℝ, ∀ t ∈ Icc t₀ (t₀ + 2 * l), ∀ x,
    ρ (localSolution t₀ l f₀) t x ≤ Mρ ∧
      ∫⁻ w, ENNReal.ofReal (localSolution t₀ l f₀ t x w) ≤ ENNReal.ofReal Mρ :=
  ⟨2 * A * d * Cd, fun t ht x => localSol_density_of_le hs.borel
    (by have := hs.data.localSol_A_pos hs.hd; have := hs.hd; positivity) hs.hCd (hs.ht₀.trans ht.1)
    hs.hden x (fun v => ⟨(hs.bounds ht x v).1, (hs.bounds ht x v).2.1⟩)⟩

/-- The profile bound for the local solution. -/
theorem profile (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) : ∃ C' : ℝ, ∀ t ∈ Icc t₀ (t₀ + 2 * l),
    ∀ x v, localSolution t₀ l f₀ t x v ≤ C' * d * B v := by
  obtain ⟨C, hC, hW⟩ := localSol_W_le_B
  have hc : 0 ≤ 2 * A * d := by have := hs.data.localSol_A_pos hs.hd; have := hs.hd; positivity
  refine ⟨2 * A * C, fun t ht x v => (hs.bounds ht x v).2.1.trans ?_⟩
  calc 2 * A * d * W t x v ≤ 2 * A * d * (C * B v) := mul_le_mul_of_nonneg_left (hW t x v) hc
    _ = _ := by ring

end LocalSolSetup

end BoltzmannBlowup.Torus
