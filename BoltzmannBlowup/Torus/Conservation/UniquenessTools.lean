module

public import BoltzmannBlowup.Torus.Construction.Lattice
public import BoltzmannBlowup.Conservation.Invariant

/-!
# Tools for uniqueness on the torus

Auxiliary results for the uniqueness argument of §2.5 (`sec:core`), see
`Torus/Conservation/Uniqueness.lean`.

* `uniqueness_cell_translate`, `uniqueness_shear`: translating a periodic
  function over the unit cell, and hence the free shear
  `(x,v) ↦ (x + s v, v)`, preserves its integral over `𝕋³ × ℝ³`.
* `uniqueness_gronwall`: Grönwall's lemma with an integrable coefficient for a
  bounded non-negative function, in extended non-negative reals.
* `uniqueness_gain_lintegral`: for the constant kernel the velocity integral
  of `Q⁺(φ,φ)` is the square of the mass of `φ`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The unit cell is measurable. -/
private theorem uniqueness_cell_measurable : MeasurableSet cell := by
  have : cell = ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Ico 0 1 := by ext x; simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

private theorem tile_sub (z : Vel) :
    ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) = 1 := by
  have key : ∀ k : Lattice, z - lat k ∈ cell ↔ k = fun i => ⌊z i⌋ := by
    intro k
    simp only [cell, mem_ofPred_eq, mem_Ico, PiLp.sub_apply, lat_apply]
    constructor
    · intro h; funext i; rw [eq_comm, Int.floor_eq_iff]
      constructor <;> linarith [h i]
    · rintro rfl i
      exact ⟨by linarith [Int.floor_le (z i)], by linarith [Int.lt_floor_add_one (z i)]⟩
  rw [tsum_eq_single (fun i => ⌊z i⌋)]
  · simp [indicator, key]
  · intro k hk; simp [indicator, key, hk]

private theorem tile_add (z : Vel) :
    ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z + lat k) = 1 := by
  have key : ∀ k : Lattice, z + lat k ∈ cell ↔ k = fun i => -⌊z i⌋ := by
    intro k
    simp only [cell, mem_ofPred_eq, mem_Ico, PiLp.add_apply, lat_apply]
    constructor
    · intro h; funext i
      have : ⌊z i⌋ = -k i := by
        rw [Int.floor_eq_iff]; push_cast
        constructor <;> linarith [h i]
      omega
    · rintro rfl i
      push_cast
      exact ⟨by linarith [Int.floor_le (z i)], by linarith [Int.lt_floor_add_one (z i)]⟩
  rw [tsum_eq_single (fun i => -⌊z i⌋)]
  · simp [indicator, key]
  · intro k hk; simp [indicator, key, hk]

/-- Translation invariance of the integral over the unit cell of a
non-negative periodic function. -/
theorem uniqueness_cell_translate {F : Vel → ℝ≥0∞} (hF : Measurable F)
    (hp : ∀ x (k : Lattice), F (x + lat k) = F x) (a : Vel) :
    ∫⁻ x in cell, F (x + a) = ∫⁻ x in cell, F x := by
  let χ : Vel → ℝ≥0∞ := cell.indicator (fun _ => 1)
  have hχ : Measurable χ := measurable_const.indicator uniqueness_cell_measurable
  have hind (G : Vel → ℝ≥0∞) : ∫⁻ x in cell, G x = ∫⁻ x, χ x * G x := by
    rw [← lintegral_indicator uniqueness_cell_measurable]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ cell <;> simp [χ, indicator, hx]
  rw [hind, hind]
  have h1 : ∫⁻ x, χ x * F (x + a) = ∫⁻ y, χ (y - a) * F y := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure Vel))
      (fun y => χ (y - a) * F y) a
    simpa only [add_sub_cancel_right] using this
  have h2 : ∫⁻ y, χ (y - a) * F y =
      ∑' k : Lattice, ∫⁻ y, χ (y - lat k) * (χ (y - a) * F y) := by
    rw [← lintegral_tsum (f := fun (k : Lattice) (y : Vel) => χ (y - lat k) * (χ (y - a) * F y))
      (fun k => Measurable.aemeasurable (by fun_prop))]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.tsum_mul_right, tile_sub, one_mul]
  have h3 (k : Lattice) : ∫⁻ y, χ (y - lat k) * (χ (y - a) * F y) =
      ∫⁻ u, χ (u - a + lat k) * (χ u * F u) := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure Vel))
      (fun y => χ (y - lat k) * (χ (y - a) * F y)) (lat k)
    rw [← this]
    refine lintegral_congr fun u => ?_
    simp only [add_sub_cancel_right, hp]
    rw [show u + lat k - a = u - a + lat k by abel]
    ring
  have h4 : ∑' k : Lattice, ∫⁻ u, χ (u - a + lat k) * (χ u * F u) = ∫⁻ u, χ u * F u := by
    rw [← lintegral_tsum (f := fun (k : Lattice) (u : Vel) => χ (u - a + lat k) * (χ u * F u))
      (fun k => Measurable.aemeasurable (by fun_prop))]
    refine lintegral_congr fun u => ?_
    rw [ENNReal.tsum_mul_right, tile_add, one_mul]
  rw [h1, h2]
  simp only [h3]
  exact h4

/-- The free shear preserves the phase integral of a non-negative function
that is periodic in position. -/
theorem uniqueness_shear {G : Vel × Vel → ℝ≥0∞} (hG : Measurable G)
    (hp : ∀ x v (k : Lattice), G (x + lat k, v) = G (x, v)) (s : ℝ) :
    ∫⁻ z, G (z.1 + s • z.2, z.2) ∂phase = ∫⁻ z, G z ∂phase := by
  have hm : Measurable (fun z : Vel × Vel => G (z.1 + s • z.2, z.2)) :=
    hG.comp (by fun_prop)
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hG.aemeasurable,
    lintegral_lintegral_swap (f := fun x v => G (x + s • v, v)) hm.aemeasurable,
    lintegral_lintegral_swap (f := fun x v => G (x, v)) hG.aemeasurable]
  refine lintegral_congr fun v => ?_
  exact uniqueness_cell_translate (F := fun x => G (x, v)) (hG.comp (by fun_prop))
    (fun x k => hp x v k) (s • v)

/-- Grönwall's lemma with an integrable coefficient: a bounded function
dominated by the integral of its product with the coefficient vanishes. -/
theorem uniqueness_gronwall {Ψ m : ℝ → ℝ≥0∞} {T : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hΨ : ∀ t ∈ Icc 0 T, Ψ t ≤ C) (hm : ∫⁻ s in Icc 0 T, m s ≠ ⊤)
    (hb : ∀ t ∈ Icc 0 T, Ψ t ≤ ∫⁻ s in Icc 0 t, m s * Ψ s) :
    ∀ t ∈ Icc 0 T, Ψ t = 0 := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict (Icc 0 T)) (f := m) hm (ε := 2⁻¹) (by simp)
  obtain ⟨η, -, hη0, hηδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hη : 0 < η := ENNReal.ofReal_pos.mp hη0
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 T, t ≤ n * η → Ψ t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht hn
      have h0 : t = 0 := le_antisymm (by simpa using hn) ht.1
      subst h0
      refine le_antisymm ((hb 0 ht).trans_eq ?_) zero_le
      exact setLIntegral_measure_zero _ _ (by simp)
    | succ n ih =>
      let a : ℝ := n * η
      let S : ℝ≥0∞ := ⨆ (s : ℝ) (_ : s ∈ Icc 0 T ∧ s ≤ (n + 1 : ℕ) * η), Ψ s
      have hSC : S ≤ C := iSup₂_le fun s hs => hΨ s hs.1
      have hS : S ≠ ⊤ := ne_top_of_le_ne_top hC hSC
      have hle : ∀ s, s ∈ Icc 0 T ∧ s ≤ (n + 1 : ℕ) * η → Ψ s ≤ S := fun s hs =>
        le_iSup₂ (f := fun (s : ℝ) (_ : s ∈ Icc 0 T ∧ s ≤ (n + 1 : ℕ) * η) => Ψ s) s hs
      have hbound : ∀ t, t ∈ Icc 0 T ∧ t ≤ (n + 1 : ℕ) * η → Ψ t ≤ S / 2 := by
        intro t ht
        have hsplit : Icc 0 t = (Icc 0 t ∩ Iic a) ∪ (Icc 0 t ∩ Ioi a) := by
          rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
        have hA : ∫⁻ s in Icc 0 t ∩ Iic a, m s * Ψ s = 0 := by
          rw [setLIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Iic)
            (g := fun _ => 0) (fun s hs => by
              simp only
              rw [ih s ⟨hs.1.1, hs.1.2.trans ht.1.2⟩ hs.2, mul_zero])]
          simp
        have hB : ∫⁻ s in Icc 0 t ∩ Ioi a, m s * Ψ s ≤
            (∫⁻ s in Icc 0 t ∩ Ioi a, m s) * S := by
          rw [← lintegral_mul_const' _ _ hS]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (measurableSet_Icc.inter measurableSet_Ioi)] with s hs
          gcongr
          exact hle s ⟨⟨hs.1.1, hs.1.2.trans ht.1.2⟩, hs.1.2.trans ht.2⟩
        have hM : ∫⁻ s in Icc 0 t ∩ Ioi a, m s ≤ 2⁻¹ := by
          refine le_of_lt (lt_of_le_of_lt ?_ (hsmall (Ioc a ((n + 1 : ℕ) * η)) ?_))
          · rw [Measure.restrict_restrict measurableSet_Ioc]
            refine lintegral_mono_set fun s hs => ⟨⟨hs.2, hs.1.2.trans ht.2⟩,
              ⟨hs.1.1, hs.1.2.trans ht.1.2⟩⟩
          · refine lt_of_le_of_lt (Measure.restrict_apply_le _ _) ?_
            rw [Real.volume_Ioc]
            convert hηδ using 2
            simp only [a]
            push_cast
            ring
        calc Ψ t ≤ ∫⁻ s in Icc 0 t, m s * Ψ s := hb t ht.1
          _ ≤ (∫⁻ s in Icc 0 t ∩ Iic a, m s * Ψ s) + ∫⁻ s in Icc 0 t ∩ Ioi a, m s * Ψ s := by
            exact (lintegral_mono_set hsplit.le).trans (lintegral_union_le _ _ _)
          _ ≤ 0 + 2⁻¹ * S := by
            rw [hA]
            exact add_le_add le_rfl (hB.trans (mul_le_mul' hM le_rfl))
          _ = S / 2 := by rw [zero_add, ENNReal.div_eq_inv_mul]
      have hS0 : S = 0 := by
        by_contra h0
        have := ENNReal.half_lt_self h0 hS
        exact absurd (iSup₂_le hbound) (not_le.mpr this)
      intro t ht hn
      exact le_antisymm ((hle t ⟨ht, hn⟩).trans_eq hS0) zero_le
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (T / η)
  exact key n t ht (ht.2.trans ((div_le_iff₀ hη).mp hn))

/-- The constant kernel weight is one. -/
theorem uniqueness_kappa_weight (v w : Vel) : ‖v - w‖ ^ κ.γ = 1 :=
  Real.rpow_zero _

/-- For the constant kernel the velocity integral of the gain `Q⁺(φ,φ)` is
the square of the mass of `φ`, by the collision change of variables. -/
theorem uniqueness_gain_lintegral {φ : Vel → ℝ} (hφ : Measurable φ) (hn : ∀ v, 0 ≤ φ v)
    (hfin : ∫⁻ v, ENNReal.ofReal (φ v) ≠ ⊤) :
    ∫⁻ v, ENNReal.ofReal (∫ z, gainTerm κ φ φ v z ∂collisionMeasure) =
      (∫⁻ v, ENNReal.ofReal (φ v)) * ∫⁻ v, ENNReal.ofReal (φ v) := by
  set A := ∫⁻ v, ENNReal.ofReal (φ v)
  let P : Vel × Vel → ℝ≥0∞ := fun p => ENNReal.ofReal (φ p.1 * φ p.2)
  have hP : Measurable P := ((hφ.comp measurable_fst).mul (hφ.comp measurable_snd)).ennreal_ofReal
  have hs (v w : Vel) : P (w,v) = P (v,w) := by simp only [P, mul_comm]
  have hjoint : Measurable (fun p : Vel × CollisionSpace =>
      ENNReal.ofReal (gainTerm κ φ φ p.1 p.2)) := by
    refine Measurable.ennreal_ofReal ?_
    unfold gainTerm postV postW
    fun_prop
  have hterm (v : Vel) : ∫⁻ z, ENNReal.ofReal (gainTerm κ φ φ v z) ∂collisionMeasure =
      ∫⁻ w, ∫⁻ σ, P (postV v w σ.val, postW v w σ.val) ∂scattering := by
    change ∫⁻ z, ENNReal.ofReal (gainTerm κ φ φ v z) ∂((volume : Measure Vel).prod scattering) = _
    have hmv : Measurable (fun z : CollisionSpace => ENNReal.ofReal (gainTerm κ φ φ v z)) := by
      refine Measurable.ennreal_ofReal ?_
      unfold gainTerm postV postW
      fun_prop
    rw [lintegral_prod (fun z : CollisionSpace => ENNReal.ofReal (gainTerm κ φ φ v z))
      hmv.aemeasurable]
    simp only [gainTerm, uniqueness_kappa_weight, one_mul, P]
  have hinv := collision_invariant_lintegral (W := fun _ => (1 : ℝ)) measurable_const
    (fun _ => zero_le_one) (fun _ _ _ _ => rfl) hP hs
  simp only [ENNReal.ofReal_one, one_mul] at hinv
  have hR : ∫⁻ v, ∫⁻ w, P (v,w) = A * A := by
    have (v : Vel) : ∫⁻ w, P (v,w) = ENNReal.ofReal (φ v) * A := by
      simp only [P, ENNReal.ofReal_mul (hn v)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    simp only [this]
    exact lintegral_mul_const' _ _ hfin
  let G := fun v : Vel => ∫⁻ z, ENNReal.ofReal (gainTerm κ φ φ v z) ∂collisionMeasure
  have hGm : Measurable G := hjoint.lintegral_prod_right'
  have hGt : ∫⁻ v, G v = A * A := by
    simp only [G, hterm]
    exact hinv.trans hR
  have hfin' : ∫⁻ v, G v ≠ ⊤ := by rw [hGt]; exact ENNReal.mul_ne_top hfin hfin
  rw [← hGt]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top' hGm.aemeasurable hfin'] with v hv
  have hmz : Measurable (fun z : CollisionSpace => gainTerm κ φ φ v z) := by
    unfold gainTerm postV postW
    fun_prop
  have hnn : 0 ≤ᵐ[collisionMeasure] (fun z => gainTerm κ φ φ v z) :=
    ae_of_all _ fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (hn _) (hn _))
  have hi : Integrable (fun z => gainTerm κ φ φ v z) collisionMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hmz.aestronglyMeasurable hnn).mp hv.ne
  exact ofReal_integral_eq_lintegral_ofReal hi hnn

end BoltzmannBlowup.Torus
