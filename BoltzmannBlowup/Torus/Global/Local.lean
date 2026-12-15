module

public import BoltzmannBlowup.Torus.Global.LocalContinuity
public import BoltzmannBlowup.Torus.Global.LocalConservation
public import BoltzmannBlowup.Torus.Global.LocalEntropy
public import BoltzmannBlowup.Torus.Global.LocalFourier

/-!
# The local extension of §5.1

`local_cauchy_proof` proves the statement `LocalCauchyStatement` of
`Global.Continuation`, the local extension after time two in §5.1
(`sec:global`), by collecting the properties of the local solution proved in
`Global.LocalContinuity`, `Global.LocalConservation`, `Global.LocalEntropy`
and `Global.LocalFourier`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-! ### The local extension -/

/-- §5.1, local extension (the statement `LocalCauchyStatement`). -/
theorem local_cauchy_proof (d A M : ℝ) (hd : 0 < d) : ∃ h : ℝ, 0 < h ∧ ∀ t₀ : ℝ, 2 ≤ t₀ →
    ∀ f₀ : Vel → Vel → ℝ, LocalData d A M t₀ f₀ → ∃ L : Gas,
      SolBetween d t₀ (t₀ + h) (∫ z, f₀ z.1 z.2 * Real.log (f₀ z.1 z.2) ∂phase) f₀ L := by
  obtain ⟨Cd, hCd, hden⟩ := localSol_density_late
  obtain ⟨Cg, hCg, hgain⟩ := localSol_gain_late
  obtain ⟨h₁, hh₁, hcont⟩ := localSol_continuous d A M hd
  obtain ⟨h₂, hh₂, hcons⟩ := localSol_conserved d A M hd
  obtain ⟨h₃, hh₃, hent⟩ := localSol_entropy_le d A M hd
  obtain ⟨h₅, hh₅, hfour⟩ := localSol_fourier d A M hd
  have hK : 0 < 2 * Cd + 2 * Cg + 1 := by positivity
  have hmA : 0 < max A 1 := lt_max_of_lt_right one_pos
  set l₀ := 1 / (16 * (max A 1 * d) * (2 * Cd + 2 * Cg + 1)) with hl₀
  have hl₀pos : 0 < l₀ := by positivity
  set l := min l₀ (min h₁ (min h₂ (min h₃ h₅))) with hldef
  have hl : 0 < l := lt_min hl₀pos (lt_min hh₁ (lt_min hh₂ (lt_min hh₃ hh₅)))
  have hl0 : l ≤ l₀ := min_le_left _ _
  have hl1 : l ≤ h₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hl2 : l ≤ h₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hl3 : l ≤ h₃ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hl5 : l ≤ h₅ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨2 * l, by positivity, fun t₀ ht₀ f₀ hf₀ => ?_⟩
  have hA := hf₀.localSol_A_pos hd
  have hsmall : 16 * (l * A * d) * (2 * Cd + 2 * Cg + 1) ≤ 1 := by
    have e : 16 * (l₀ * max A 1 * d) * (2 * Cd + 2 * Cg + 1) = 1 := by
      rw [hl₀]; field_simp
    refine le_trans ?_ e.le
    gcongr
    exact le_max_left _ _
  have hs : LocalSolSetup d A M Cd Cg t₀ l f₀ :=
    ⟨hd, ht₀, hl, hCd.le, hCg.le, hden, hgain, hf₀, hsmall⟩
  obtain ⟨C, hC⟩ := hs.log_bound
  have hcons' := hcons l hl hl2 t₀ ht₀ f₀ hf₀
  have hcont' := hcont l hl hl1 t₀ ht₀ f₀ hf₀
  exact ⟨localSolution t₀ l f₀, hs.borel, hs.periodic, hs.init, fun t ht x v => hs.pos ht x v,
    hs.lines, hcons', hcont',
    fun t ht => localSol_entropy_integrable hs.borel (hcons' t ht) (fun x v => (hs.bounds ht x v).1)
      (hC t ht),
    hent l hl hl3 t₀ ht₀ f₀ hf₀,
    localSol_scheffe hcont' hcons' (fun t ht x v => (hs.bounds ht x v).1),
    ⟨2 * A, fun t ht x v => (hs.bounds ht x v).2.1⟩, hfour l hl hl5 t₀ ht₀ f₀ hf₀,
    ⟨C, hC⟩, hs.density, hs.profile⟩

end BoltzmannBlowup.Torus
