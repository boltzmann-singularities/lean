module

public import BoltzmannBlowup.Torus.Defs
public import BoltzmannBlowup.Torus.Conservation.UniquenessTools
public import BoltzmannBlowup.Comparison.Pointwise
public import BoltzmannBlowup.Characteristics.GainEstimate

/-!
# Uniqueness on the torus

Lu's argument in the last paragraph of §2.5 ("Conservation and uniqueness"
in `sec:core`), in abstract form: a non-negative conservative mild solution
`f` of `eq:boltz` (1.1) on `[0,T] × 𝕋³ × ℝ³` whose density is bounded by an
integrable function of time agrees almost everywhere with every other
non-negative conservative mild solution `g` with the same datum.

With `k = min(f,g)` and `a₊ = (f-g)₊`, the positive part satisfies on almost
every characteristic (`Comparison.positive_rhs_le`,
`comparison_positive_integral`)
`a₊(t) ≤ ∫₀ᵗ [Q(f,f) - Q(k,k) + k ρ_{|f-g|}]`.
Integrating over `𝕋³ × ℝ³`, the free shear preserves phase integrals of
periodic functions (`uniqueness_shear`), and for the constant kernel both
`∫ Q⁺(h,h) dv` and `∫ h ρ_h dv` equal `ρ_h²` (`uniqueness_gain_lintegral`), so
the two diagonal collision operators integrate to zero. Equal masses give
`‖f-g‖₁ = 2‖a₊‖₁`, hence `‖a₊(t)‖₁ ≤ 2 ∫₀ᵗ M ‖a₊‖₁`, and Grönwall
(`uniqueness_gronwall`) concludes.

Main declaration `unique_of_density`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannBlowup.Torus

open Comparison

variable {d T : ℝ} {f g : Gas}

/-- Periodicity of a gas in position, as an equality of velocity slices. -/
private def PerGas (h : Gas) : Prop := ∀ s x (k : Lattice), h s (x + lat k) = h s x

private theorem perGas_of (hf : Periodic f) : PerGas f :=
  fun s x k => funext fun v => hf s x v k

private theorem perGas_shared (hf : PerGas f) (hg : PerGas g) : PerGas (shared f g) := by
  intro s x k; funext v; simp only [shared, hf s x k, hg s x k]

private theorem perGas_gap (hf : PerGas f) (hg : PerGas g) : PerGas (gap f g) := by
  intro s x k; funext v; simp only [gap, hf s x k, hg s x k]

private theorem perGas_gain {a b : Gas} (ha : PerGas a) (hb : PerGas b) :
    PerGas (gain κ a b) := by
  intro s x k; funext v; simp only [gain, ha s x k, hb s x k]

private theorem perGas_sink {a b : Gas} (ha : PerGas a) (hb : PerGas b) :
    PerGas (sink κ a b) := by
  intro s x k; funext v; simp only [sink, loss, ha s x k, hb s x k]

private theorem perGas_pos (hf : PerGas f) (hg : PerGas g) :
    PerGas (fun s x v => max (f s x v - g s x v) 0) := by
  intro s x k; funext v; simp only [hf s x k, hg s x k]

/-- The gas evaluated along the free line with initial point `p.2` at time `p.1`. -/
private def tr (h : Gas) (p : ℝ × Vel × Vel) : ℝ := h p.1 (p.2.1 + p.1 • p.2.2) p.2.2

private theorem tr_measurable {h : Gas} (hb : BorelGas h) : Measurable (tr h) :=
  hb.comp (by fun_prop : Measurable fun p : ℝ × Vel × Vel => (p.1, p.2.1 + p.1 • p.2.2, p.2.2))

private theorem slice_measurable {h : Gas} (hb : BorelGas h) (s : ℝ) :
    Measurable (fun z : Vel × Vel => h s z.1 z.2) :=
  hb.comp (by fun_prop : Measurable fun z : Vel × Vel => (s, z.1, z.2))

private theorem vslice_measurable {h : Gas} (hb : BorelGas h) (s : ℝ) (x : Vel) :
    Measurable (h s x) :=
  hb.comp (by fun_prop : Measurable fun v : Vel => (s, x, v))

/-- The free shear preserves the phase integral of a periodic gas. -/
private theorem shear_gas {h : Gas} (hb : BorelGas h) (hp : PerGas h) (s : ℝ) :
    ∫⁻ z, ENNReal.ofReal (h s (z.1 + s • z.2) z.2) ∂phase =
      ∫⁻ z, ENNReal.ofReal (h s z.1 z.2) ∂phase :=
  uniqueness_shear (G := fun z => ENNReal.ofReal (h s z.1 z.2))
    (slice_measurable hb s).ennreal_ofReal (fun x v k => by simp only [hp s x k]) s

/-- Space-time integral along free lines equals the time integral of the
phase integrals. -/
private theorem slab_lintegral {h : Gas} (hb : BorelGas h) (hp : PerGas h) (t : ℝ) :
    ∫⁻ p, ENNReal.ofReal (tr h p) ∂((volume.restrict (Icc 0 t)).prod phase) =
      ∫⁻ s in Icc 0 t, ∫⁻ z, ENNReal.ofReal (h s z.1 z.2) ∂phase := by
  rw [lintegral_prod _ (tr_measurable hb).ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun s => shear_gas hb hp s

private theorem ofReal_integral_le {φ : Vel → ℝ} (hn : ∀ v, 0 ≤ φ v) :
    ENNReal.ofReal (∫ v, φ v) ≤ ∫⁻ v, ENNReal.ofReal (φ v) := by
  by_cases hi : Integrable φ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  · rw [integral_undef hi]; simp

private theorem loss_kappa (h : Gas) (s : ℝ) (x v : Vel) :
    loss κ h s x v = ∫ w, h s x w := by
  simp only [loss, uniqueness_kappa_weight, one_mul]

/-- Velocity identities at a point of space: both the gain and the loss of
`h` have velocity integral `ρ_h²`. -/
private theorem velocity_sq {h : Gas} {s : ℝ} {x : Vel} (hb : BorelGas h)
    (hn : ∀ v, 0 ≤ h s x v) (hfin : ∫⁻ v, ENNReal.ofReal (h s x v) ≠ ⊤) :
    ∫⁻ v, ENNReal.ofReal (gain κ h h s x v) =
        (∫⁻ v, ENNReal.ofReal (h s x v)) * ∫⁻ v, ENNReal.ofReal (h s x v) ∧
    ∫⁻ v, ENNReal.ofReal (sink κ h h s x v) =
        (∫⁻ v, ENNReal.ofReal (h s x v)) * ∫⁻ v, ENNReal.ofReal (h s x v) := by
  have hm := vslice_measurable hb s x
  refine ⟨uniqueness_gain_lintegral hm hn hfin, ?_⟩
  have hi : Integrable (h s x) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ hn)).mp hfin
  have hl : ENNReal.ofReal (loss κ h s x 0) = ∫⁻ v, ENNReal.ofReal (h s x v) := by
    rw [loss_kappa]; exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)
  have he (v : Vel) : ENNReal.ofReal (sink κ h h s x v) =
      ENNReal.ofReal (h s x v) * ∫⁻ v, ENNReal.ofReal (h s x v) := by
    rw [sink, ENNReal.ofReal_mul (hn v), ← hl, loss_kappa, loss_kappa]
  simp only [he]
  exact lintegral_mul_const' _ _ hfin

/-- The phase integral of the gain equals that of the loss and is bounded
by the density bound times the mass. -/
private theorem phase_sq {h : Gas} {s : ℝ} {Mx : ℝ≥0∞} (hb : BorelGas h)
    (hn : ∀ x v, 0 ≤ h s x v) (hA : ∀ x, ∫⁻ v, ENNReal.ofReal (h s x v) ≤ Mx)
    (hMx : Mx ≠ ⊤) :
    ∫⁻ z, ENNReal.ofReal (gain κ h h s z.1 z.2) ∂phase =
        ∫⁻ z, ENNReal.ofReal (sink κ h h s z.1 z.2) ∂phase ∧
    ∫⁻ z, ENNReal.ofReal (gain κ h h s z.1 z.2) ∂phase ≤
        Mx * ∫⁻ z, ENNReal.ofReal (h s z.1 z.2) ∂phase := by
  have hfin (x : Vel) : ∫⁻ v, ENNReal.ofReal (h s x v) ≠ ⊤ := ne_top_of_le_ne_top hMx (hA x)
  have hG := slice_measurable (gain_measurable κ hb hb) s
  have hL := slice_measurable (sink_measurable κ hb hb) s
  rw [lintegral_prod _ hG.ennreal_ofReal.aemeasurable,
    lintegral_prod _ hL.ennreal_ofReal.aemeasurable,
    lintegral_prod _ (slice_measurable hb s).ennreal_ofReal.aemeasurable]
  refine ⟨lintegral_congr fun x => ?_, ?_⟩
  · exact (velocity_sq hb (hn x) (hfin x)).1.trans (velocity_sq hb (hn x) (hfin x)).2.symm
  · rw [← lintegral_const_mul' _ _ hMx]
    refine lintegral_mono fun x => ?_
    rw [(velocity_sq hb (hn x) (hfin x)).1]
    exact mul_le_mul' (hA x) le_rfl

/-- The mixed loss `k ρ_{|f-g|}` is bounded by the density bound times the
phase integral of `|f-g|`. -/
private theorem phase_mixed {a b : Gas} {s : ℝ} {Mx : ℝ≥0∞} (ha : BorelGas a) (hb : BorelGas b)
    (hn : ∀ x v, 0 ≤ a s x v) (hbn : ∀ x v, 0 ≤ b s x v)
    (hA : ∀ x, ∫⁻ v, ENNReal.ofReal (a s x v) ≤ Mx) :
    ∫⁻ z, ENNReal.ofReal (sink κ a b s z.1 z.2) ∂phase ≤
        Mx * ∫⁻ z, ENNReal.ofReal (b s z.1 z.2) ∂phase := by
  have hL := slice_measurable (sink_measurable κ ha hb) s
  rw [lintegral_prod _ hL.ennreal_ofReal.aemeasurable,
    lintegral_prod _ (slice_measurable hb s).ennreal_ofReal.aemeasurable,
    ← lintegral_const_mul'' _ ((slice_measurable hb s).ennreal_ofReal.lintegral_prod_right'.aemeasurable)]
  refine lintegral_mono fun x => ?_
  have hle (v : Vel) : ENNReal.ofReal (sink κ a b s x v) ≤
      ENNReal.ofReal (a s x v) * ∫⁻ w, ENNReal.ofReal (b s x w) := by
    rw [sink, ENNReal.ofReal_mul (hn x v), loss_kappa]
    exact mul_le_mul' le_rfl (ofReal_integral_le (hbn x))
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_mul_const'' _ (vslice_measurable ha s x).ennreal_ofReal.aemeasurable]
  exact mul_le_mul' (hA x) le_rfl

/-- Comparison of the positive part on one characteristic shared by the
two mild equations. -/
private theorem line_cmp {z : Vel × Vel} {t : ℝ}
    (hfn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ f s x v) (hgn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ g s x v)
    (hfz : MildLine d T f z) (hgz : MildLine d T g z) (ht : t ∈ Icc 0 T)
    (hI : IntegrableOn (fun s => majorant κ f g s (z.1 + s • z.2) z.2) (Icc 0 t)) :
    max (f t (z.1 + t • z.2) z.2 - g t (z.1 + t • z.2) z.2) 0 ≤
      ∫ s in Icc 0 t, majorant κ f g s (z.1 + s • z.2) z.2 := by
  let F (s : ℝ) := collisionRhs κ f s (z.1 + s • z.2) z.2
  let G (s : ℝ) := collisionRhs κ g s (z.1 + s • z.2) z.2
  let Dl (s : ℝ) := F s - G s
  have hF : IntegrableOn F (Icc 0 T) := hfz.gain_time.integrable.sub hfz.loss_time
  have hG : IntegrableOn G (Icc 0 T) := hgz.gain_time.integrable.sub hgz.loss_time
  have sub {s : ℝ} (hs : s ∈ Icc 0 T) : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ r in Icc 0 s, Dl r) = f s (z.1 + s • z.2) z.2 - g s (z.1 + s • z.2) z.2 := by
    simp only [Dl]
    rw [integral_sub (hF.mono_set (sub hs)) (hG.mono_set (sub hs)),
      hfz.equation s hs, hgz.equation s hs, add_sub_add_left_eq_sub]
  rw [← he t ht]
  have hD : IntegrableOn Dl (Icc 0 t) :=
    (hF.mono_set (sub ht)).integrable.sub (hG.mono_set (sub ht))
  refine comparison_positive_integral ht.1 hD hI ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (sub ht) hfz.velocity,
    ae_restrict_of_ae_restrict_of_subset (sub ht) hgz.velocity] with s hs hfv hgv
  have hst := sub ht hs
  rw [he s hst]
  exact positive_rhs_le (k := κ) (f := f) (g := g) (t := s) (x := z.1 + s • z.2) (v := z.2)
    (hfn s hst _) (hgn s hst _) hfv.1 (by simpa only [uniqueness_kappa_weight, one_mul] using hfv.2)
    hgv.1 (by simpa only [uniqueness_kappa_weight, one_mul] using hgv.2)

/-- **Uniqueness on the torus** (§2.5, after Lu): a non-negative conservative
mild solution whose density is bounded by an integrable function of time
agrees almost everywhere on the slab with every non-negative conservative
mild solution with the same datum. -/
theorem unique_of_density {d T : ℝ} {f g : Gas} (hf : ConservativeMildOn d T f)
    (hρ : ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, t ≠ 1 → ∀ x, ∫⁻ w, ENNReal.ofReal (f t x w) ≤ ENNReal.ofReal (M t))
    (hg : ConservativeMildOn d T g) :
    ∀ᵐ p ∂(volume.restrict (Icc 0 T)).prod phase, f p.1 p.2.1 p.2.2 = g p.1 p.2.1 p.2.2 := by
  classical
  obtain ⟨M, hMi, hMb⟩ := hρ
  have hfn := hf.nonneg
  have hgn := hg.nonneg
  have hfb := hf.borel
  have hgb := hg.borel
  have hfp := perGas_of hf.periodic
  have hgp := perGas_of hg.periodic
  let N : ℝ := ∫ z, datum d z.1 z.2 ∂phase
  have hfI : ∀ t ∈ Icc 0 T, Integrable (fun z : Vel × Vel => f t z.1 z.2) phase :=
    fun t ht => by simpa only [one_mul] using (hf.conserved t ht).1.1
  have hgI : ∀ t ∈ Icc 0 T, Integrable (fun z : Vel × Vel => g t z.1 z.2) phase :=
    fun t ht => by simpa only [one_mul] using (hg.conserved t ht).1.1
  have hfN : ∀ t ∈ Icc 0 T, ∫ z, f t z.1 z.2 ∂phase = N :=
    fun t ht => by simpa only [one_mul] using (hf.conserved t ht).1.2
  have hgN : ∀ t ∈ Icc 0 T, ∫ z, g t z.1 z.2 ∂phase = N :=
    fun t ht => by simpa only [one_mul] using (hg.conserved t ht).1.2
  have hfL : ∀ t ∈ Icc 0 T, ∫⁻ z, ENNReal.ofReal (f t z.1 z.2) ∂phase = ENNReal.ofReal N := by
    intro t ht
    rw [← hfN t ht, ofReal_integral_eq_lintegral_ofReal (hfI t ht)
      (ae_of_all _ fun z => hfn t ht _ _)]
  let Ψ : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ z, ENNReal.ofReal (max (f t z.1 z.2 - g t z.1 z.2) 0) ∂phase
  have hΨC : ∀ t ∈ Icc 0 T, Ψ t ≤ ENNReal.ofReal N := by
    intro t ht
    rw [← hfL t ht]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    exact max_le (by linarith [hgn t ht z.1 z.2]) (hfn t ht _ _)
  have hgap : ∀ t ∈ Icc 0 T,
      ∫⁻ z, ENNReal.ofReal (gap f g t z.1 z.2) ∂phase = 2 * Ψ t := by
    intro t ht
    have hF := hfI t ht
    have hG := hgI t ht
    have hP : Integrable (fun z : Vel × Vel => max (f t z.1 z.2 - g t z.1 z.2) 0) phase :=
      (hF.sub hG).pos_part
    have hA : Integrable (fun z : Vel × Vel => gap f g t z.1 z.2) phase := (hF.sub hG).abs
    have heq : (fun z : Vel × Vel => gap f g t z.1 z.2) = fun z =>
        2 * max (f t z.1 z.2 - g t z.1 z.2) 0 - (f t z.1 z.2 - g t z.1 z.2) := by
      funext z
      simp only [gap]
      rcases le_total 0 (f t z.1 z.2 - g t z.1 z.2) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    have hint : ∫ z, gap f g t z.1 z.2 ∂phase =
        2 * ∫ z, max (f t z.1 z.2 - g t z.1 z.2) 0 ∂phase := by
      have hD : Integrable (fun z : Vel × Vel => f t z.1 z.2 - g t z.1 z.2) phase := hF.sub hG
      rw [heq, integral_sub (hP.const_mul 2) hD, integral_const_mul,
        integral_sub hF hG, hfN t ht, hgN t ht, sub_self, sub_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ fun z => abs_nonneg _), hint,
      ENNReal.ofReal_mul zero_le_two, ofReal_integral_eq_lintegral_ofReal hP
        (ae_of_all _ fun z => le_max_right _ _), ENNReal.ofReal_ofNat]
  have hMfin : ∫⁻ s in Icc 0 T, ENNReal.ofReal (M s) ≠ ⊤ := hMi.lintegral_lt_top.ne
  have hposb : BorelGas (fun s x v => max (f s x v - g s x v) 0) :=
    (hfb.sub hgb).max measurable_const
  have hlines : ∀ᵐ z ∂phase, MildLine d T f z ∧ MildLine d T g z :=
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod
      (Measure.AbsolutelyContinuous.refl _)).ae_le (hf.lines.and hg.lines)
  have hb : ∀ t ∈ Icc 0 T, Ψ t ≤ ∫⁻ s in Icc 0 t, 2 * ENNReal.ofReal (M s) * Ψ s := by
    intro t ht
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    let ν := (volume.restrict (Icc 0 t)).prod phase
    let k := shared f g
    have hkb : BorelGas k := Measurable.min hfb (Measurable.max hgb measurable_const)
    have hkp : PerGas k := perGas_shared hfp hgp
    have hgapb : BorelGas (gap f g) := gap_measurable hfb hgb
    have hgapp : PerGas (gap f g) := perGas_gap hfp hgp
    have hkn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ k s x v :=
      fun s hs x v => le_min (hfn s hs x v) (le_max_right _ _)
    have hkA : ∀ s ∈ Icc 0 T, s ≠ 1 → ∀ x,
        ∫⁻ v, ENNReal.ofReal (k s x v) ≤ ENNReal.ofReal (M s) :=
      fun s hs hs1 x => (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
        (hMb s hs hs1 x)
    have hkL : ∀ s ∈ Icc 0 T, ∫⁻ z, ENNReal.ofReal (k s z.1 z.2) ∂phase ≤ ENNReal.ofReal N :=
      fun s hs => (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq
        (hfL s hs)
    have hgood : ∀ᵐ s ∂volume.restrict (Icc 0 t), s ∈ Icc 0 t ∧ s ≠ 1 := by
      have h1 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), s ≠ 1 :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := 1)))
      filter_upwards [ae_restrict_mem measurableSet_Icc, h1] with s hs hs1
      exact ⟨hs, hs1⟩
    have hmono : ∀ {c c' : ℝ → ℝ≥0∞}, (∀ s ∈ Icc 0 t, s ≠ 1 → c s ≤ c' s) →
        ∫⁻ s in Icc 0 t, c s ≤ ∫⁻ s in Icc 0 t, c' s :=
      fun h => lintegral_mono_ae (hgood.mono fun s hs => h s hs.1 hs.2)
    have hfinB : ∀ C : ℝ≥0∞, C ≠ ⊤ → ∫⁻ s in Icc 0 t, ENNReal.ofReal (M s) * C ≠ ⊤ := by
      intro C hC
      rw [lintegral_mul_const' _ _ hC]
      exact ENNReal.mul_ne_top (ne_top_of_le_ne_top hMfin (lintegral_mono_set sub)) hC
    -- the five gases
    have hGFb : BorelGas (gain κ f f) := gain_measurable κ hfb hfb
    have hLFb : BorelGas (sink κ f f) := sink_measurable κ hfb hfb
    have hGKb : BorelGas (gain κ k k) := gain_measurable κ hkb hkb
    have hLKb : BorelGas (sink κ k k) := sink_measurable κ hkb hkb
    have hRb : BorelGas (sink κ k (gap f g)) := sink_measurable κ hkb hgapb
    have hfst : ∀ᵐ p ∂ν, p.1 ∈ Icc 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Icc)
    have hnn : ∀ h : Gas, (∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ h s x v) → 0 ≤ᵐ[ν] tr h := by
      intro h hn
      filter_upwards [hfst] with p hp
      exact hn p.1 (sub hp) _ _
    have hGFn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ gain κ f f s x v :=
      fun s hs x v => gain_nonneg κ v (hfn s hs x) (hfn s hs x)
    have hGKn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ gain κ k k s x v :=
      fun s hs x v => gain_nonneg κ v (hkn s hs x) (hkn s hs x)
    have hLFn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ sink κ f f s x v :=
      fun s hs x v => sink_nonneg κ (hfn s hs) (hfn s hs) x v
    have hLKn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ sink κ k k s x v :=
      fun s hs x v => sink_nonneg κ (hkn s hs) (hkn s hs) x v
    have hRn : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ sink κ k (gap f g) s x v :=
      fun s hs x v => sink_nonneg κ (hkn s hs) (fun x v => abs_nonneg _) x v
    -- slab lintegrals
    have hsF := fun s (hs : s ∈ Icc 0 T) (hs1 : s ≠ 1) =>
      phase_sq hfb (hfn s hs) (hMb s hs hs1) ENNReal.ofReal_ne_top
    have hsK := fun s (hs : s ∈ Icc 0 T) (hs1 : s ≠ 1) =>
      phase_sq hkb (hkn s hs) (hkA s hs hs1) ENNReal.ofReal_ne_top
    have hsR := fun s (hs : s ∈ Icc 0 T) (hs1 : s ≠ 1) =>
      phase_mixed hkb hgapb (hkn s hs) (fun x v => abs_nonneg _) (hkA s hs hs1)
    have hJGF := slab_lintegral hGFb (perGas_gain hfp hfp) t
    have hJLF := slab_lintegral hLFb (perGas_sink hfp hfp) t
    have hJGK := slab_lintegral hGKb (perGas_gain hkp hkp) t
    have hJLK := slab_lintegral hLKb (perGas_sink hkp hkp) t
    have hJR := slab_lintegral hRb (perGas_sink hkp hgapp) t
    have eF : ∫⁻ p, ENNReal.ofReal (tr (gain κ f f) p) ∂ν =
        ∫⁻ p, ENNReal.ofReal (tr (sink κ f f) p) ∂ν := by
      rw [hJGF, hJLF]
      exact lintegral_congr_ae (hgood.mono fun s hs => (hsF s (sub hs.1) hs.2).1)
    have eK : ∫⁻ p, ENNReal.ofReal (tr (gain κ k k) p) ∂ν =
        ∫⁻ p, ENNReal.ofReal (tr (sink κ k k) p) ∂ν := by
      rw [hJGK, hJLK]
      exact lintegral_congr_ae (hgood.mono fun s hs => (hsK s (sub hs.1) hs.2).1)
    have fF : ∫⁻ p, ENNReal.ofReal (tr (gain κ f f) p) ∂ν ≠ ⊤ := by
      rw [hJGF]
      refine ne_top_of_le_ne_top (hfinB (ENNReal.ofReal N) ENNReal.ofReal_ne_top) (hmono fun s hs hs1 => ?_)
      exact (hsF s (sub hs) hs1).2.trans_eq (by rw [hfL s (sub hs)])
    have fK : ∫⁻ p, ENNReal.ofReal (tr (gain κ k k) p) ∂ν ≠ ⊤ := by
      rw [hJGK]
      refine ne_top_of_le_ne_top (hfinB (ENNReal.ofReal N) ENNReal.ofReal_ne_top) (hmono fun s hs hs1 => ?_)
      exact (hsK s (sub hs) hs1).2.trans (mul_le_mul' le_rfl (hkL s (sub hs)))
    have hRle : ∫⁻ p, ENNReal.ofReal (tr (sink κ k (gap f g)) p) ∂ν ≤
        ∫⁻ s in Icc 0 t, 2 * ENNReal.ofReal (M s) * Ψ s := by
      rw [hJR]
      refine hmono fun s hs hs1 => (hsR s (sub hs) hs1).trans (le_of_eq ?_)
      rw [hgap s (sub hs)]
      ring
    have fR : ∫⁻ p, ENNReal.ofReal (tr (sink κ k (gap f g)) p) ∂ν ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ hRle
      refine ne_top_of_le_ne_top (hfinB (2 * ENNReal.ofReal N) (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)) (hmono fun s hs hs1 => ?_)
      rw [mul_comm 2 (ENNReal.ofReal (M s)), mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hΨC s (sub hs)))
    -- integrability and the value of the integrated majorant
    have hint : ∀ h : Gas, BorelGas h → (∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ h s x v) →
        ∫⁻ p, ENNReal.ofReal (tr h p) ∂ν ≠ ⊤ →
        Integrable (tr h) ν ∧ ∫ p, tr h p ∂ν = (∫⁻ p, ENNReal.ofReal (tr h p) ∂ν).toReal := by
      intro h hb hn hfin
      have hm := (tr_measurable hb).aestronglyMeasurable (μ := ν)
      exact ⟨(lintegral_ofReal_ne_top_iff_integrable hm (hnn h hn)).mp hfin,
        integral_eq_lintegral_of_nonneg_ae (hnn h hn) hm⟩
    obtain ⟨iGF, vGF⟩ := hint _ hGFb hGFn fF
    obtain ⟨iLF, vLF⟩ := hint _ hLFb hLFn (eF ▸ fF)
    obtain ⟨iGK, vGK⟩ := hint _ hGKb hGKn fK
    obtain ⟨iLK, vLK⟩ := hint _ hLKb hLKn (eK ▸ fK)
    obtain ⟨iR, vR⟩ := hint _ hRb hRn fR
    have hsplit : tr (majorant κ f g) = fun p =>
        (tr (gain κ f f) p + tr (sink κ k k) p + tr (sink κ k (gap f g)) p) -
          (tr (sink κ f f) p + tr (gain κ k k) p) := by
      funext p
      simp only [tr, majorant, collisionRhs, sink, k]
      ring
    have iU := (iGF.add iLK).add iR
    have iL := iLF.add iGK
    have htm : Integrable (tr (majorant κ f g)) ν := by
      rw [hsplit]; exact iU.sub iL
    have hval : ∫ p, tr (majorant κ f g) p ∂ν =
        (∫⁻ p, ENNReal.ofReal (tr (sink κ k (gap f g)) p) ∂ν).toReal := by
      rw [hsplit]
      change ∫ p, ((tr (gain κ f f) + tr (sink κ k k) + tr (sink κ k (gap f g))) -
        (tr (sink κ f f) + tr (gain κ k k))) p ∂ν = _
      rw [integral_sub' iU iL, integral_add' (iGF.add iLK) iR, integral_add' iGF iLK,
        integral_add' iLF iGK, vGF, vLF, vGK, vLK, vR, eF, eK]
      ring
    -- integrate the line comparison
    have hposp := perGas_pos hfp hgp
    have hPm : Measurable (fun z : Vel × Vel =>
        max (f t (z.1 + t • z.2) z.2 - g t (z.1 + t • z.2) z.2) 0) :=
      (tr_measurable hposb).comp (by fun_prop : Measurable fun z : Vel × Vel => (t, z))
    have hPl : ∫⁻ z, ENNReal.ofReal
        (max (f t (z.1 + t • z.2) z.2 - g t (z.1 + t • z.2) z.2) 0) ∂phase = Ψ t :=
      shear_gas hposb hposp t
    have hPi : Integrable (fun z : Vel × Vel =>
        max (f t (z.1 + t • z.2) z.2 - g t (z.1 + t • z.2) z.2) 0) phase :=
      (lintegral_ofReal_ne_top_iff_integrable hPm.aestronglyMeasurable
        (ae_of_all _ fun z => le_max_right _ _)).mp
        (hPl ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hΨC t ht))
    have hcmp : ∫ z, max (f t (z.1 + t • z.2) z.2 - g t (z.1 + t • z.2) z.2) 0 ∂phase ≤
        ∫ p, tr (majorant κ f g) p ∂ν := by
      rw [integral_prod_symm _ htm]
      refine integral_mono_ae hPi htm.integral_prod_right ?_
      filter_upwards [hlines, htm.prod_left_ae] with z hz hzI
      exact line_cmp hfn hgn hz.1 hz.2 ht hzI
    calc Ψ t = ENNReal.ofReal
          (∫ z, max (f t (z.1 + t • z.2) z.2 - g t (z.1 + t • z.2) z.2) 0 ∂phase) := by
          rw [ofReal_integral_eq_lintegral_ofReal hPi (ae_of_all _ fun z => le_max_right _ _),
            hPl]
      _ ≤ ENNReal.ofReal (∫ p, tr (majorant κ f g) p ∂ν) := ENNReal.ofReal_le_ofReal hcmp
      _ = ∫⁻ p, ENNReal.ofReal (tr (sink κ k (gap f g)) p) ∂ν := by
          rw [hval, ENNReal.ofReal_toReal fR]
      _ ≤ _ := hRle
  have hm : ∫⁻ s in Icc 0 T, 2 * ENNReal.ofReal (M s) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_ne_top (by simp) hMfin
  have hz := uniqueness_gronwall (Ψ := Ψ) (m := fun s => 2 * ENNReal.ofReal (M s))
    ENNReal.ofReal_ne_top hΨC hm hb
  have hslice : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂phase, f t z.1 z.2 = g t z.1 z.2 := by
    intro t ht
    have hmeas : Measurable (fun z : Vel × Vel =>
        ENNReal.ofReal (max (f t z.1 z.2 - g t z.1 z.2) 0)) :=
      (slice_measurable hposb t).ennreal_ofReal
    have hae := (lintegral_eq_zero_iff hmeas).mp (hz t ht)
    have hle : (fun z : Vel × Vel => f t z.1 z.2) ≤ᵐ[phase] fun z => g t z.1 z.2 := by
      filter_upwards [hae] with z hz
      have : max (f t z.1 z.2 - g t z.1 z.2) 0 ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
      linarith [le_max_left (f t z.1 z.2 - g t z.1 z.2) 0]
    exact (integral_eq_iff_of_ae_le (hfI t ht) (hgI t ht) hle).mp
      ((hfN t ht).trans (hgN t ht).symm)
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.borel hg.borel)).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hslice t ht

end BoltzmannBlowup.Torus
