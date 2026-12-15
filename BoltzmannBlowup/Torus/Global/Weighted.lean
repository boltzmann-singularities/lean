module

public import BoltzmannBlowup.Torus.Global.APrioriBase
public import BoltzmannBlowup.Torus.Global.WeightedGain
public import BoltzmannBlowup.Torus.Global.WeightedDensity

/-!
# The weighted Gronwall bounds

The estimate `apriori_weighted` of §5.1 (`sec:global`): a uniform Fourier
bound suffices for the continuation. The Fourier bound bounds the density for
`t ≥ 2` (`gronwall_density_bound`). The gain is then linear in the weighted
supremum (`gronwall_gain_b`, `gronwall_gain_W`), and Gronwall's lemma along
the free lines (`gronwall_gronwall`) bounds first `A_B = sup g ⟨v⟩³` and then
`A_W = sup g / W`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Gronwall's lemma -/

private theorem exp_integral {a t c l : ℝ} (hl : 0 < l) :
    ∫ s in a..t, c * Real.exp (l * (s - a)) = c / l * (Real.exp (l * (t - a)) - 1) := by
  have hd : ∀ s ∈ uIcc a t, HasDerivAt (fun s => c / l * Real.exp (l * (s - a)))
      (c * Real.exp (l * (s - a))) s := by
    intro s _
    have h := (((hasDerivAt_id' s).sub_const a).const_mul l).exp.const_mul (c / l)
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s => c * Real.exp (l * (s - a))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

/-- Gronwall's lemma in the form used along free lines: if a bound by `ψ` on
`[a,T]` implies the bound by `α + β ∫_a^t ψ`, then the bound
`2 α e^{(2β+1)(t-a)}` holds, starting from any constant bound. -/
private theorem gronwall_gronwall {ι : Type*} (F w : ℝ → ι → ℝ) (hw : ∀ t i, 0 ≤ w t i) {a T α β C₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (hbase : ∀ t ∈ Icc a T, ∀ i, F t i ≤ C₀ * w t i)
    (hstep : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ s, 0 ≤ ψ s) →
      (∀ s ∈ Icc a T, ∀ i, F s i ≤ ψ s * w s i) →
      ∀ t ∈ Icc a T, ∀ i, F t i ≤ (α + β * ∫ s in a..t, ψ s) * w t i) :
    ∀ t ∈ Icc a T, ∀ i, F t i ≤ 2 * α * Real.exp ((2 * β + 1) * (t - a)) * w t i := by
  set l := 2 * β + 1 with hl
  have hl0 : 0 < l := by linarith
  set E : ℝ → ℝ := fun t => Real.exp (l * (t - a)) with hE
  have hE1 : ∀ t ∈ Icc a T, 1 ≤ E t := fun t ht =>
    Real.one_le_exp (mul_nonneg hl0.le (by linarith [ht.1]))
  -- the propagated bound
  have hprop : ∀ c : ℝ, 0 ≤ c → (∀ t ∈ Icc a T, ∀ i, F t i ≤ c * E t * w t i) →
      ∀ t ∈ Icc a T, ∀ i, F t i ≤ (α + c / 2) * E t * w t i := by
    intro c hc hP t ht i
    have h := hstep (fun s => c * E s) (by fun_prop) (fun s => by positivity) hP t ht i
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (hw t i))
    rw [exp_integral hl0]
    have h1 := hE1 t ht
    have hEt : 0 ≤ E t := by positivity
    have hb : β * (c / l * (E t - 1)) ≤ c / 2 * E t := by
      have : β * (c / l) ≤ c / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hl0 (by norm_num)]
        nlinarith
      have h2 : β * (c / l * (E t - 1)) = β * (c / l) * (E t - 1) := by ring
      rw [h2]
      nlinarith [mul_nonneg (mul_nonneg hβ (div_nonneg hc hl0.le)) (by linarith : (0 : ℝ) ≤ E t - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  -- iterate
  set c : ℕ → ℝ := fun n => Nat.rec C₀ (fun _ c => α + c / 2) n with hc
  have hc0 : ∀ n, 0 ≤ c n := by
    intro n; induction n with
    | zero => exact hC₀
    | succ n ih => show 0 ≤ α + c n / 2; positivity
  have hcb : ∀ n, c n ≤ 2 * α + C₀ * (1 / 2) ^ n := by
    intro n; induction n with
    | zero => show C₀ ≤ _; simp; linarith
    | succ n ih =>
        show α + c n / 2 ≤ _
        rw [pow_succ]; linarith
  have hP : ∀ n, ∀ t ∈ Icc a T, ∀ i, F t i ≤ c n * E t * w t i := by
    intro n; induction n with
    | zero =>
        intro t ht i
        refine (hbase t ht i).trans (mul_le_mul_of_nonneg_right ?_ (hw t i))
        show C₀ ≤ C₀ * E t
        nlinarith [hE1 t ht]
    | succ n ih => exact hprop (c n) (hc0 n) ih
  intro t ht i
  have hwt := hw t i
  have hEt : 0 ≤ E t := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / ((C₀ + 1) * (E t * w t i + 1)) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := hP n t ht i
  have h2 : c n * E t * w t i ≤ (2 * α + C₀ * (1 / 2) ^ n) * E t * w t i :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcb n) hEt) hwt
  have h3 : C₀ * (1 / 2) ^ n * (E t * w t i) ≤ ε := by
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hq : (1 / 2 : ℝ) ^ n * ((C₀ + 1) * (E t * w t i + 1)) ≤ ε := by
      rw [lt_div_iff₀ (by positivity)] at hn; exact hn.le
    nlinarith [mul_nonneg hp (mul_nonneg hC₀ (mul_nonneg hEt hwt)), mul_nonneg hp hC₀,
      mul_nonneg hp (mul_nonneg hEt hwt)]
  have h4 : (2 * α + C₀ * (1 / 2) ^ n) * E t * w t i =
      2 * α * E t * w t i + C₀ * (1 / 2) ^ n * (E t * w t i) := by ring
  linarith

/-! ### The gain and the free lines -/

/-- The gain is bounded by its non-negative lower integral. -/
private theorem gronwall_gain_le {f : Gas} {s : ℝ} {X v : Vel} {C : ℝ} (hC : 0 ≤ C)
    (hm : Measurable (f s X)) (hnn : ∀ u, 0 ≤ f s X u)
    (h : ∫⁻ p, ENNReal.ofReal (f s X (postV v p.1 p.2.val) * f s X (postW v p.1 p.2.val))
      ∂collisionMeasure ≤ ENNReal.ofReal C) :
    gain κ f f s X v ≤ C := by
  have hγ : κ.γ = 0 := rfl
  have he : gain κ f f s X v = ∫ p, f s X (postV v p.1 p.2.val) * f s X (postW v p.1 p.2.val)
      ∂collisionMeasure := by
    unfold gain gainTerm
    simp only [hγ, Real.rpow_zero, one_mul]
  have hmeas : Measurable (fun p : CollisionSpace =>
      f s X (postV v p.1 p.2.val) * f s X (postW v p.1 p.2.val)) := by
    exact (hm.comp (by unfold postV; fun_prop)).mul (hm.comp (by unfold postW; fun_prop))
  rw [he, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => mul_nonneg (hnn _) (hnn _))
    hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/-- Along a free line the loss can be dropped: `G(t, y+tv, v) ≤ G(2, y+2v, v) + ∫ Q⁺`. -/
private theorem gronwall_line_le {G : Gas} {T : ℝ} (hlines : ∀ z, MildLineFrom 2 T G z)
    (hpos : ∀ s ∈ Icc 2 T, ∀ x v, 0 < G s x v) {t : ℝ} (ht : t ∈ Icc 2 T) (y v : Vel) :
    G t (y + t • v) v ≤ G 2 (y + (2 : ℝ) • v) v +
      ∫ s in Icc 2 t, gain κ G G s (y + s • v) v := by
  have hl := hlines (y, v)
  have heq := hl.equation t ht
  simp only at heq
  have hsub : Icc 2 t ⊆ Icc 2 T := Icc_subset_Icc_right ht.2
  have hg := hl.gain_time.mono_set hsub
  have hlo := hl.loss_time.mono_set hsub
  rw [heq]
  unfold collisionRhs
  rw [integral_sub hg hlo]
  have hnn : 0 ≤ ∫ s in Icc 2 t, G s (y + s • v) v * loss κ G s (y + s • v) v := by
    refine setIntegral_nonneg measurableSet_Icc fun s hs => ?_
    have hs' : s ∈ Icc 2 T := hsub hs
    refine mul_nonneg (hpos s hs' _ _).le ?_
    exact integral_nonneg fun w => mul_nonneg (by positivity) (hpos s hs' _ _).le
  linarith

/-- Comparison of time integrals with a continuous bound. -/
private theorem gronwall_integral_le {φ ψ : ℝ → ℝ} {t : ℝ} (ht : 2 ≤ t) (hφ : IntegrableOn φ (Icc 2 t))
    (hψ : Continuous ψ) (hle : ∀ s ∈ Icc 2 t, φ s ≤ ψ s) :
    ∫ s in Icc 2 t, φ s ≤ ∫ s in (2 : ℝ)..t, ψ s := by
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_on hφ (hψ.integrableOn_Icc) measurableSet_Icc hle

/-! ### The weighted bound -/

/-- §5.1, the two Gronwall bounds. The Fourier bound bounds the density
`‖ρ_g‖_∞` by summation at `η = 0` (`τ ≤ -1` for `t ≥ 2`, `gronwall_density_bound`).
Then `Q⁺(g,g) ≲ A ⟨v⟩⁻³ ‖ρ_g‖_∞` for `g ≤ A ⟨v⟩⁻³` (`gronwall_gain_b`) and
Gronwall's lemma along the free lines bounds `A` on `[2,T₁]` from `f(2) ≲ εB`;
next `Q⁺(g,g) ≲ A_W P (A + ‖ρ_g‖_∞)` (`gronwall_gain_W`) and Gronwall bounds
`A_W = sup g/W` from `f(2) ≤ 2εW(2)`, `W` being invariant under free
transport. -/
theorem apriori_weighted (M₀ M ε' : ℝ) : ∀ T₁ : ℝ, ∃ Γ : ℝ, ∀ d : ℝ, 0 < d → d ≤ ε' →
    ∀ f₂ : Vel → Vel → ℝ, StartData d M₀ f₂ → ∀ T ≤ T₁, ∀ G : Gas,
      SolBetween d 2 T (datumEntropy d) f₂ G →
      (∀ t ∈ Icc 2 T, FourierBound (M * d) (G t) t) →
      ∀ t ∈ Icc 2 T, ∀ x v, G t x v ≤ Γ * d * W t x v := by
  intro T₁
  obtain ⟨Cb, hCb, hgb⟩ := gronwall_gain_b
  obtain ⟨Cw, hCw, hgw⟩ := gronwall_gain_W T₁
  obtain ⟨CWB, hCWB, hWB⟩ := W_le_B
  set C₀ := 2 * CWB with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  -- the Gronwall constant for the amplitude `e`; it increases with `e`
  set Γf : ℝ → ℝ := fun e => 2 * 2 * Real.exp ((2 * (Cw * (2 * C₀ *
    Real.exp ((2 * (Cb * (|M| * e * gronwallCρ)) + 1) * (T₁ - 2)) * e +
      |M| * e * gronwallCρ)) + 1) * (T₁ - 2)) with hΓf
  refine ⟨Γf ε', fun d hd hdε f₂ hs => ?_⟩
  set ρb := |M| * d * gronwallCρ with hρb
  have hρb0 : 0 ≤ ρb := mul_nonneg (by positivity) gronwall_Cρ_nonneg
  set βA := Cb * ρb with hβA
  set aM := 2 * C₀ * Real.exp ((2 * βA + 1) * (T₁ - 2)) with haM
  have haM0 : 0 ≤ aM := by positivity
  set βB := Cw * (aM * d + ρb) with hβB
  have hΓle : 2 ≤ T₁ → 2 * 2 * Real.exp ((2 * βB + 1) * (T₁ - 2)) ≤ Γf ε' := by
    intro hT₁
    have hT0 : 0 ≤ T₁ - 2 := by linarith
    have hCρ := gronwall_Cρ_nonneg
    simp only [hΓf, hβB, haM, hβA, hρb]
    gcongr
  intro T hT G hG hF
  have hsub₁ : ∀ s ∈ Icc (2 : ℝ) T, s ∈ Icc (2 : ℝ) T₁ := fun s hs => ⟨hs.1, hs.2.trans hT⟩
  have hcont : ∀ s ∈ Icc (2 : ℝ) T, Continuous (fun z : Vel × Vel => G s z.1 z.2) := by
    intro s hs
    refine hG.continuous.comp_continuous (f := fun z : Vel × Vel => (s, z.1, z.2))
      (by fun_prop) fun z => ?_
    exact ⟨hs, trivial⟩
  have hmeas : ∀ s ∈ Icc (2 : ℝ) T, ∀ X, Measurable (G s X) := fun s hs X =>
    ((hcont s hs).comp (continuous_const.prodMk continuous_id)).measurable
  have hnn : ∀ s ∈ Icc (2 : ℝ) T, ∀ X u, 0 ≤ G s X u := fun s hs X u => (hG.pos s hs X u).le
  have hdens : ∀ s ∈ Icc (2 : ℝ) T, ∀ X,
      ∫⁻ w, ENNReal.ofReal (G s X w) ≤ ENNReal.ofReal ρb := by
    intro s hs X
    obtain ⟨Mρ, hMρ⟩ := hG.density
    have hτ : 1 ≤ |τ s| := by
      rw [τ, abs_of_nonpos (by linarith [hs.1])]; linarith [hs.1]
    have hF' : FourierBound (|M| * d) (G s) s :=
      (hF s hs).mono (mul_le_mul_of_nonneg_right (le_abs_self M) hd.le)
    exact gronwall_density_bound (hcont s hs) (fun x v k => hG.periodic s x v k)
      (fun x v => hnn s hs x v) ⟨Mρ, fun x => (hMρ s hs x).2⟩ hτ hF' X
  -- first Gronwall bound: `G ≲ d ⟨v⟩⁻³`
  have hA : ∀ t ∈ Icc (2 : ℝ) T, ∀ i : Vel × Vel, G t i.1 i.2 ≤
      2 * C₀ * Real.exp ((2 * βA + 1) * (t - 2)) * (d / bracket i.2 ^ 3) := by
    obtain ⟨C'', hC''⟩ := hG.profile
    refine gronwall_gronwall (fun (t : ℝ) (i : Vel × Vel) => G t i.1 i.2)
      (fun (_ : ℝ) (i : Vel × Vel) => d / bracket i.2 ^ 3)
      (fun _ i => div_nonneg hd.le (pow_pos (gronwall_br_pos i.2) 3).le) hC₀0 (by positivity)
      (le_max_right C'' 0) ?_ ?_
    · intro t ht i
      refine (hC'' t ht i.1 i.2).trans ?_
      have hB := gronwall_B_le_br i.2
      have hB0 := (B_pos i.2).le
      calc C'' * d * B i.2 ≤ max C'' 0 * d * B i.2 := by gcongr; exact le_max_left _ _
        _ ≤ max C'' 0 * d * (1 / bracket i.2 ^ 3) := by gcongr
        _ = _ := by ring
    · intro ψ hψc hψ0 hP t ht i
      obtain ⟨x, v⟩ := i
      set y := x - t • v
      set V := bracket v
      have hV : 0 < V := gronwall_br_pos v
      have hl := gronwall_line_le hG.lines hG.pos ht y v
      rw [show y + t • v = x from sub_add_cancel x _] at hl
      have h2 : G 2 (y + (2 : ℝ) • v) v ≤ C₀ * (d / V ^ 3) := by
        rw [hG.init]
        refine (hs.le_W _ v).trans ?_
        have hB := gronwall_B_le_br v
        have hB0 := (B_pos v).le
        calc 2 * d * W 2 (y + (2 : ℝ) • v) v ≤ 2 * d * (CWB * B v) := by
              gcongr; exact hWB _ _ _
          _ = C₀ * d * B v := by rw [hC₀]; ring
          _ ≤ C₀ * d * (1 / V ^ 3) := by gcongr
          _ = _ := by ring
      set K := Cb * ρb * (d / V ^ 3)
      have hK : 0 ≤ K := by positivity
      have hint : ∫ s in Icc 2 t, gain κ G G s (y + s • v) v ≤ ∫ s in (2 : ℝ)..t, ψ s * K := by
        refine gronwall_integral_le ht.1 ((hG.lines (y, v)).gain_time.mono_set
          (Icc_subset_Icc_right ht.2)) (by fun_prop) fun s hs => ?_
        have hs' : s ∈ Icc (2 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        have hψs := hψ0 s
        refine gronwall_gain_le (by positivity) (hmeas s hs' _) (hnn s hs' _) ?_
        refine (hgb (G s (y + s • v)) (hmeas s hs' _) (hnn s hs' _) (ψ s * d) ρb (by positivity)
          hρb0 (fun u => ?_) (hdens s hs' _) v).trans (le_of_eq ?_)
        · have := hP s hs' (y + s • v, u)
          simp only at this
          rw [mul_div_assoc]; exact this
        · congr 1; simp only [K]; ring
      rw [intervalIntegral.integral_mul_const] at hint
      calc G t x v ≤ C₀ * (d / V ^ 3) + (∫ s in (2 : ℝ)..t, ψ s) * K := by linarith
        _ = (C₀ + βA * ∫ s in (2 : ℝ)..t, ψ s) * (d / V ^ 3) := by simp only [K, βA]; ring
  -- second Gronwall bound: `G ≲ d W`
  have hAM : ∀ s ∈ Icc (2 : ℝ) T, ∀ X u, G s X u ≤ aM * d / bracket u ^ 3 := by
    intro s hs X u
    refine (hA s hs (X, u)).trans ?_
    have he : Real.exp ((2 * βA + 1) * (s - 2)) ≤ Real.exp ((2 * βA + 1) * (T₁ - 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2, hT]) (by positivity))
    have hdu : 0 ≤ d / bracket u ^ 3 := div_nonneg hd.le (pow_pos (gronwall_br_pos u) 3).le
    rw [haM, mul_div_assoc]
    gcongr
  have hB : ∀ t ∈ Icc (2 : ℝ) T, ∀ i : Vel × Vel, G t i.1 i.2 ≤
      2 * 2 * Real.exp ((2 * βB + 1) * (t - 2)) * (d * W t i.1 i.2) := by
    obtain ⟨A, hA'⟩ := hG.normW
    refine gronwall_gronwall (fun (t : ℝ) (i : Vel × Vel) => G t i.1 i.2)
      (fun (t : ℝ) (i : Vel × Vel) => d * W t i.1 i.2)
      (fun t i => mul_nonneg hd.le (W_pos _ _ _).le) (by norm_num) (by positivity)
      (le_max_right A 0) ?_ ?_
    · intro t ht i
      refine (hA' t ht i.1 i.2).trans ?_
      have hW0 := (W_pos t i.1 i.2).le
      calc A * d * W t i.1 i.2 ≤ max A 0 * d * W t i.1 i.2 := by gcongr; exact le_max_left _ _
        _ = _ := by ring
    · intro ψ hψc hψ0 hP t ht i
      obtain ⟨x, v⟩ := i
      set y := x - t • v
      have hl := gronwall_line_le hG.lines hG.pos ht y v
      rw [show y + t • v = x from sub_add_cancel x _] at hl
      have hWt : W 2 (y + (2 : ℝ) • v) v = W t x v := by
        have h := W_transported t 2 x v
        rw [show flight t 2 x v = y + (2 : ℝ) • v by
          simp only [flight, y, sub_smul]; abel] at h
        exact h
      have h2 : G 2 (y + (2 : ℝ) • v) v ≤ 2 * (d * W t x v) := by
        rw [hG.init, ← hWt]
        refine (hs.le_W _ v).trans (le_of_eq ?_)
        ring
      have hPW : P v ≤ W t x v := by
        unfold W; linarith [H_pos t x v]
      set K := Cw * (aM * d + ρb) * (d * W t x v)
      have hK : 0 ≤ K := by have := (W_pos t x v).le; positivity
      have hint : ∫ s in Icc 2 t, gain κ G G s (y + s • v) v ≤ ∫ s in (2 : ℝ)..t, ψ s * K := by
        refine gronwall_integral_le ht.1 ((hG.lines (y, v)).gain_time.mono_set
          (Icc_subset_Icc_right ht.2)) (by fun_prop) fun s hs => ?_
        have hs' : s ∈ Icc (2 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        have hψs := hψ0 s
        refine gronwall_gain_le (by positivity) (hmeas s hs' _) (hnn s hs' _) ?_
        refine (hgw s (hsub₁ s hs') (y + s • v) (G s (y + s • v)) (hmeas s hs' _) (hnn s hs' _)
          (aM * d) (ψ s * d) ρb (by positivity) (by positivity) hρb0
          (fun u => hAM s hs' _ u) (fun u => ?_) (hdens s hs' _) v).trans ?_
        · have := hP s hs' (y + s • v, u)
          simp only at this
          rw [mul_assoc]; exact this
        · refine ENNReal.ofReal_le_ofReal ?_
          have hP0 := (P_pos v).le
          calc Cw * (ψ s * d) * (aM * d + ρb) * P v
              ≤ Cw * (ψ s * d) * (aM * d + ρb) * W t x v := by gcongr
            _ = ψ s * K := by simp only [K]; ring
      rw [intervalIntegral.integral_mul_const] at hint
      calc G t x v ≤ 2 * (d * W t x v) + (∫ s in (2 : ℝ)..t, ψ s) * K := by linarith
        _ = (2 + βB * ∫ s in (2 : ℝ)..t, ψ s) * (d * W t x v) := by simp only [K, βB]; ring
  intro t ht x v
  refine (hB t ht (x, v)).trans ?_
  have he : Real.exp ((2 * βB + 1) * (t - 2)) ≤ Real.exp ((2 * βB + 1) * (T₁ - 2)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2, hT]) (by positivity))
  have hW0 := (W_pos t x v).le
  have hΓ := hΓle (by linarith [ht.1, ht.2, hT])
  calc 2 * 2 * Real.exp ((2 * βB + 1) * (t - 2)) * (d * W t x v)
      ≤ 2 * 2 * Real.exp ((2 * βB + 1) * (T₁ - 2)) * (d * W t x v) := by gcongr
    _ ≤ Γf ε' * (d * W t x v) := by gcongr
    _ = _ := by ring

end BoltzmannBlowup.Torus
