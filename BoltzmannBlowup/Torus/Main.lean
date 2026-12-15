module

public import BoltzmannBlowup.Torus.Construction.Facts
public import BoltzmannBlowup.Torus.Global.Main
public import BoltzmannBlowup.Torus.Conservation.Uniqueness
public import BoltzmannBlowup.Torus.Conservation.Continuity
public import BoltzmannBlowup.Torus.Statement
public import BoltzmannBlowup.Torus.Regularity.BeforeFocus
public import BoltzmannBlowup.Torus.Datum.Properties
public import BoltzmannBlowup.Torus.Fourier.Endpoints
public import BoltzmannBlowup.Torus.Fourier.TimeTwo
public import BoltzmannBlowup.Torus.Losses.Assembly

/-!
# Theorem 1 of the periodic paper

`torusTheorem` proves `TorusTheorem` (`theo:main`, stated in
`Torus/Statement.lean`) by gluing the slab solution of §2–§4 on `[0,2]`
(`sec:core`, `sec:reg`, `sec:trace`) and its global continuation of §5
(`sec:global`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Torus

/-- The derivative of a function at a point is that of its first iterated derivative. -/
private theorem fderiv_eq_iteratedFDeriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (z : E) :
    fderiv ℝ g z = (continuousMultilinearCurryFin1 ℝ E ℝ) (iteratedFDeriv ℝ 1 g z) := by
  ext w
  simp [iteratedFDeriv_one_apply]

/-- **Theorem 1** of *Finite-time singularities for the Boltzmann equation in
the periodic box*. -/
theorem torusTheorem : TorusTheorem := by
  obtain ⟨εg, hεg, -, Cg, Qg, hglob⟩ := global_continuation localCauchyStatement aPrioriStatement
  obtain ⟨εr, hεr, -, hreg⟩ := slab_phase_smooth
  obtain ⟨εf, hεf, -, CH, hfour⟩ := slab_fourier_endpoints
  obtain ⟨εl, hεl, -, hloss⟩ := slab_losses
  refine ⟨min (min ε₂ εg) (min εr (min εf εl)),
    lt_min (lt_min ε₂_pos hεg) (lt_min hεr (lt_min hεf hεl)), max Cg CH, Qg,
    fun d hd hds => ?_⟩
  have hd2 : d ≤ ε₂ := hds.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdg : d ≤ εg := hds.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdr : d ≤ εr := hds.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdf : d ≤ εf :=
    hds.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdl : d ≤ εl :=
    hds.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd1 : d ≤ ε₁ := hd2.trans ε₂_le
  refine ⟨datum_properties hd, ?_⟩
  obtain ⟨F, hFeq, hFb, hFper, hFbd, hFlines, hFcons, hFc, hFent, hFw, hFprof, hFden⟩ :=
    hglob d hd hdg (slabFacts_of_fourier fourier_uniform hd hd2)
  obtain ⟨-, hrhs, -, hder, hderiv⟩ :=
    (Classical.choose_spec slab_continuity).2.2 d hd (hd2.trans (min_le_right _ _))
  obtain ⟨hsm, hjet⟩ := hreg d hd hdr
  obtain ⟨⟨hsob, hsobc⟩, hhol, hH4⟩ := hfour d hd hdf
  obtain ⟨hlossH, hlossS⟩ := hloss d hd hdl
  set f := slabSol d with hf_def
  have hEq : ∀ t ∈ Icc (0 : ℝ) 2, F t = f t := fun t ht => funext₂ fun x v => hFeq t ht x v
  have hEqo : ∀ t ∈ Ico (0 : ℝ) 1, F t = f t :=
    fun t ht => hEq t ⟨ht.1, ht.2.le.trans one_le_two⟩
  -- the characteristic derivative of `F` before time one
  have hchar : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y v, HasDerivWithinAt (fun s => F s (y + s • v) v)
      (collisionRhs κ F t (y + t • v) v) (Ici 0) t := by
    intro t ht y v
    rw [collisionRhs_congr (hEqo t ht)]
    refine (hder t ht y v).congr_of_eventuallyEq ?_ (hFeq t ⟨ht.1, ht.2.le.trans one_le_two⟩ _ _)
    have h2 : Iio (2 : ℝ) ∈ 𝓝 t := Iio_mem_nhds (ht.2.trans one_lt_two)
    filter_upwards [inter_mem_nhdsWithin (Ici 0) h2] with s hs
    exact hFeq s ⟨hs.1, hs.2.le⟩ _ _
  -- the mild problem on every slab
  have hmild : ∀ T : ℝ, 0 ≤ T → ConservativeMildOn d T F := fun T hT =>
    ⟨hFb, hFper, fun t ht x v => (hFbd t ht.1 x v).1.le, fun t ht => hFcons t ht.1,
      ae_of_all _ (hFlines T hT)⟩
  -- the slices of the solution before time one
  have hslice : ∀ t ∈ Ico (0 : ℝ) 1,
      (fun z : Vel × Vel => F t z.1 z.2) = fun z => f t z.1 z.2 := fun t ht => by
    rw [hEqo t ht]
  refine ⟨F, ⟨fun x v => (hFeq 0 ⟨le_rfl, zero_le_two⟩ x v).trans (slabSol_zero hd hd1 x v),
    hFper, fun t ht x v => (hFbd t ht x v).1, hmild, hFlines, ?_, hFc, hFent, hFw, hFprof, ?_,
    ?_, ?_, ?_, fun t ht y v => hchar t ht y v, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun t ht x v => (hFbd t ht x v).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)⟩
  · -- uniqueness
    intro T g hg
    rcases le_or_gt 0 T with hT | hT
    · obtain ⟨M, hMi, hMb⟩ := hFden T
      exact unique_of_density (hmild T hT) ⟨M, hMi, fun t ht h1 x => (hMb t ht h1 x).2⟩ hg
    · simp [Icc_eq_empty (not_le.mpr hT)]
  · -- the density in `L¹_t L^∞_x`
    intro T
    obtain ⟨M, hMi, hMb⟩ := hFden T
    exact ⟨M, hMi, fun t ht h1 x => (hMb t ht h1 x).1⟩
  · -- `C¹` before time one
    refine contDiffOn_one_of_characteristic (fun t ht => ?_) ?_ ?_ hchar
    · rw [hslice t ht]; exact (hsm t ht).of_le (by norm_num)
    · have h1 := hjet 1 (by norm_num)
      refine (((continuousMultilinearCurryFin1 ℝ (Vel × Vel) ℝ).continuous.comp_continuousOn
        h1)).congr fun p hp => ?_
      simp only [Function.comp_apply]
      rw [hslice p.1 hp.1, fderiv_eq_iteratedFDeriv_one]
    · refine hrhs.congr fun p hp => ?_
      exact collisionRhs_congr (hEqo p.1 hp.1) _ _
  · -- phase derivatives through order eight
    refine ⟨fun t ht => by rw [hslice t ht]; exact hsm t ht, fun j hj => ?_⟩
    refine (hjet j hj).congr fun p hp => ?_
    simp only
    rw [hslice p.1 hp.1]
  · -- both collision integrals before time one
    intro t ht x v
    have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht.2.le.trans one_le_two⟩
    obtain ⟨hb, -, -, -, hbd⟩ := slabSol_spec hd hd1
    rw [hEqo t ht]
    obtain ⟨hgain, hloss'⟩ := conservation_slice_integrable hb hd.le ht2 ht.2.ne
      (fun y w => ⟨(hbd t ht2 y w).1, (hbd t ht2 y w).2.1⟩) x
    exact ⟨hgain v, hloss'⟩
  · -- continuity in `H^{s*}` on `[0,2]`
    refine ⟨fun t ht => by rw [hEq t ht]; exact hsob t ht, fun t₀ ht₀ => ?_⟩
    refine (hsobc t₀ ht₀).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hEq t ht, hEq t₀ ht₀]
  · -- (1.3)
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    refine ⟨(slab_density_atTop hd hd1).congr' ?_, hderiv.congr' ?_⟩
    · filter_upwards [hev] with t ht
      simp only [ρ, density]
      rw [hEq t ⟨ht.1.le, ht.2.le.trans one_le_two⟩]
    · filter_upwards [hev] with t ht
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds ht.1 (ht.2.trans one_lt_two)] with s hs
      exact (hFeq s ⟨hs.1.le, hs.2.le⟩ 0 0).symm
  · -- (1.4)
    intro U hU h0 α hα1 hα2
    obtain ⟨h1, h2, h3⟩ := hlossH U hU h0 α hα1 hα2
    have h1' : F 1 = f 1 := hEq 1 ⟨zero_le_one, one_le_two⟩
    refine ⟨h1.congr' ?_, fun t ht => by rw [hEqo t ht]; exact h2 t ht, by rw [h1']; exact h3⟩
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [hEqo t ⟨ht.1.le, ht.2⟩]
  · -- (1.5)
    intro χ hχ
    obtain ⟨h1, h2⟩ := hlossS χ hχ
    have h1' : F 1 = f 1 := hEq 1 ⟨zero_le_one, one_le_two⟩
    refine ⟨fun s hs hs' => ⟨(h1 s hs hs').1.congr' ?_, fun t ht => ?_⟩, fun s hs => ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [hEqo t ⟨ht.1.le, ht.2⟩]
    · rw [hEqo t ht]; exact (h1 s hs hs').2 t ht
    · rw [h1']; exact h2 s hs
  · -- the endpoint `C^{2,1/2}` bound
    intro t ht v
    rw [hEq t ht]
    obtain ⟨h2, hb⟩ := hhol t ht v
    exact ⟨h2, hb.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le))⟩
  · -- the endpoint `H⁴` continuity
    intro χ hχ
    obtain ⟨h1, h2⟩ := hH4 χ hχ
    refine ⟨fun t ht => by rw [hEq t ht]; exact h1 t ht, fun t₀ ht₀ => (h2 t₀ ht₀).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hEq t ht, hEq t₀ ht₀]

end BoltzmannBlowup.Torus
