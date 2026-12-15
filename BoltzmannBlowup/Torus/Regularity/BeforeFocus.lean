module

public import BoltzmannBlowup.Torus.Regularity.Collision
public import BoltzmannBlowup.Torus.Regularity.Volterra
public import BoltzmannBlowup.Torus.Regularity.Jet
public import BoltzmannBlowup.Torus.Regularity.Time
public import BoltzmannBlowup.Torus.Datum.Analytic
public import BoltzmannBlowup.Torus.Regularity.Limit

/-!
# Regularity before focusing (§3.1–§3.3)

Before the focusing time the slab solution is `C⁸` in all phase variables,
with derivatives jointly continuous in time and phase on `[0,1) × ℝ⁶`
(`slab_phase_smooth`).

The proof follows §3.

* The signed iterates (`eq:signed`) converge to the slab solution
  (`signedIter_tendsto`, `Torus/Regularity/Signed.lean`).
* In the moving frame `y = x + τ v` the signed iteration is a time
  integral at a fixed phase point. Hence phase regularity passes from the
  collision term to the next iterate (`signedSlabMap_regular`, using
  `Torus/Regularity/Time.lean`), and every iterate is phase regular
  (`signedIter_regular`).
* The Volterra inequality of §3.3 for the weighted jet norm `N_8`
  (`jetNorm`, `Torus/Regularity/Jet.lean`) gives factorial bounds, which
  dominate the Fréchet derivatives on `[0,S] × B_r`
  (`signedIter_factorial`).
* The abstract limit theorem `slab_limit_regular`
  (`Torus/Regularity/Limit.lean`) transfers the regularity to the limit.

The analytic input of §3.1–§3.2 enters through two lemmas, proved in separate files:
`collision_regular` (the collision term of a phase-regular density with
bounded jets is phase regular) and `signedIter_jet_volterra` (the two
Volterra inequalities of §3.3).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-! ### Phase regularity of the iterates -/

/-- The shear `(x,v) ↦ (v,0)`. -/
private def shearCLM : (Vel × Vel) →L[ℝ] (Vel × Vel) :=
  (ContinuousLinearMap.snd ℝ Vel Vel).prod 0

private theorem shear_continuous (c : ℝ → ℝ) (hc : Continuous c) :
    Continuous (fun t => ContinuousLinearMap.id ℝ (Vel × Vel) + c t • shearCLM) :=
  continuous_const.add (hc.smul continuous_const)

private theorem shear_apply (a : ℝ) (z : Vel × Vel) :
    (ContinuousLinearMap.id ℝ (Vel × Vel) + a • shearCLM) z = (z.1 + a • z.2, z.2) := by
  refine Prod.ext ?_ ?_ <;> simp [shearCLM]

/-- The free part of the iteration in the moving frame does not depend on time. -/
private theorem datum_moving_contDiff (d : ℝ) :
    ContDiff ℝ 8 (fun w : Vel × Vel => datum d (w.1 - w.2) w.2) :=
  (datum_contDiff d).comp (f := fun w : Vel × Vel => (w.1 - w.2, w.2))
    ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd)

/-- The step of the induction: the signed map preserves phase regularity
for inputs with bounded jets. -/
theorem signedSlabMap_regular {d : ℝ} {g : Gas} (hg : PhaseRegular g)
    (hjet : ∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M) :
    PhaseRegular (signedSlabMap d g) := by
  have hQ := collision_regular hg hjet
  -- the collision term in the moving frame
  have h1 := frame_family_regular hQ (fun s => ContinuousLinearMap.id ℝ (Vel × Vel) + (-τ s) • shearCLM)
    (shear_continuous _ (by unfold τ; fun_prop))
  -- integrated in time
  have h2 := (integral_family_regular h1).1
  -- plus the free part
  have h3 := (FamilyRegular.const (N := 8) (datum_moving_contDiff d)).add h2
  -- back to the original frame
  have h4 := frame_family_regular h3 (fun t => ContinuousLinearMap.id ℝ (Vel × Vel) + τ t • shearCLM)
    (shear_continuous _ (by unfold τ; fun_prop))
  refine h4.congr fun t ht => ?_
  funext z
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  simp only [shear_apply, signedSlabMap, ht2, ↓reduceIte, collisionGas, free]
  congr 1
  · congr 1
    unfold τ; module
  · refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    simp only [flight]
    congr 1
    unfold τ; module

/-- Every signed iterate is phase regular before the focus. -/
theorem signedIter_regular {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (n : ℕ) :
    PhaseRegular (signedIter d n) := by
  induction n with
  | zero =>
    exact (FamilyRegular.const (N := 8) (f := fun _ : Vel × Vel => (0 : ℝ))
      contDiff_const).congr fun t _ => rfl
  | succ n ih =>
    refine signedSlabMap_regular ih fun S hS => ?_
    obtain ⟨B, M, -, -, hV⟩ := signedIter_jet_volterra hd hds S hS
    exact ⟨M, fun t ht => (hV t ht).1 n⟩

/-- Every signed iterate is `C⁸` in phase at each time before the focus. -/
private theorem signedIter_contDiff {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (n : ℕ) :
    ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ 8 (fun z : Vel × Vel => signedIter d n t z.1 z.2) := by
  intro t ht
  have h := (signedIter_regular hd hds n).1 t ht
  have h8 : ((8 : ℕ) : WithTop ℕ∞) = 8 := by norm_num
  rw [h8] at h
  exact h

/-- The phase derivatives of order at most eight of every signed iterate
are jointly continuous on `[0,1) × ℝ⁶`. -/
private theorem signedIter_iteratedFDeriv_continuousOn {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (n : ℕ) :
    ∀ j ≤ 8, ContinuousOn (fun p : ℝ × Vel × Vel =>
      iteratedFDeriv ℝ j (fun z : Vel × Vel => signedIter d n p.1 z.1 z.2) p.2)
      (Ico 0 1 ×ˢ univ) :=
  (signedIter_regular hd hds n).2

/-- The weighted jet norm does not see subtraction of zero. -/
private theorem iterDiff_zero (d : ℝ) : iterDiff d 0 = signedIter d 1 := by
  funext t x v
  simp [iterDiff, signedIter_zero]

/-- Factorial bounds for the differences of the phase derivatives of
consecutive signed iterates on `[0,S] × B_r`, `S < 1` (§3.3). -/
theorem signedIter_factorial {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    ∀ S < 1, ∀ r : ℝ, ∃ C : ℝ, ∀ n, ∀ j ≤ 8, ∀ t ∈ Icc 0 S, ∀ z : Vel × Vel, ‖z‖ ≤ r →
      ‖iteratedFDeriv ℝ j (fun z : Vel × Vel => signedIter d (n + 1) t z.1 z.2) z -
        iteratedFDeriv ℝ j (fun z : Vel × Vel => signedIter d n t z.1 z.2) z‖ ≤
        C ^ (n + 1) / n.factorial := by
  intro S hS r
  obtain ⟨B, M, hB, hM, hV⟩ := signedIter_jet_volterra hd hds S hS
  obtain ⟨c, hc, hdom⟩ := jet_domination r
  have hfac := volterra_factorial (δ := fun n t => jetNorm (iterDiff d n) t) hB hM
    (fun t ht => by simpa only [iterDiff_zero] using (hV t ht).1 1)
    (fun n t ht => (hV t ht).2 n)
  refine ⟨max (c * M) (B * max S 0), fun n j hj t ht z hz => ?_⟩
  have hS0 : 0 ≤ S := ht.1.trans ht.2
  rw [max_eq_left hS0]
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  have htS : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hδ := hfac n t ht
  have hfin : jetNorm (iterDiff d n) t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hδ
  have hreal : (jetNorm (iterDiff d n) t).toReal ≤ M * (B * t) ^ n / n.factorial :=
    ENNReal.toReal_le_of_le_ofReal (by have := ht.1; positivity) hδ
  have hD := hdom (iterDiff d n) t ht2 hfin j hj z hz
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
  have hsub : iteratedFDeriv ℝ j (fun z : Vel × Vel => iterDiff d n t z.1 z.2) z =
      iteratedFDeriv ℝ j (fun z : Vel × Vel => signedIter d (n + 1) t z.1 z.2) z -
        iteratedFDeriv ℝ j (fun z : Vel × Vel => signedIter d n t z.1 z.2) z := by
    have e : (fun z : Vel × Vel => iterDiff d n t z.1 z.2) =
        (fun z : Vel × Vel => signedIter d (n + 1) t z.1 z.2) -
          (fun z : Vel × Vel => signedIter d n t z.1 z.2) := rfl
    rw [e, iteratedFDeriv_sub_apply
      ((signedIter_contDiff hd hds (n + 1) t htS).contDiffAt.of_le hj')
      ((signedIter_contDiff hd hds n t htS).contDiffAt.of_le hj')]
  rw [← hsub]
  refine hD.trans ?_
  set C := max (c * M) (B * S)
  have hC1 : c * M ≤ C := le_max_left _ _
  have hC2 : B * S ≤ C := le_max_right _ _
  have hBt : 0 ≤ B * t := mul_nonneg hB ht.1
  have hBS : B * t ≤ B * S := mul_le_mul_of_nonneg_left ht.2 hB
  have hpow : (B * t) ^ n ≤ C ^ n :=
    pow_le_pow_left₀ hBt (hBS.trans hC2) n
  have hf : (0 : ℝ) < n.factorial := by positivity
  calc c * (jetNorm (iterDiff d n) t).toReal ≤ c * (M * (B * t) ^ n / n.factorial) :=
        mul_le_mul_of_nonneg_left hreal hc
    _ = c * M * (B * t) ^ n / n.factorial := by ring
    _ ≤ C * C ^ n / n.factorial := by gcongr
    _ = C ^ (n + 1) / n.factorial := by ring

/-- §3: before the focusing time the slab solution is `C⁸` in phase, with
phase derivatives of order at most eight jointly continuous on
`[0,1) × ℝ⁶`. -/
theorem slab_phase_smooth : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    (∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ 8 (fun z : Vel × Vel => slabSol d t z.1 z.2)) ∧
    ∀ j ≤ 8, ContinuousOn (fun p : ℝ × Vel × Vel =>
      iteratedFDeriv ℝ j (fun z : Vel × Vel => slabSol d p.1 z.1 z.2) p.2) (Ico 0 1 ×ˢ univ) := by
  refine ⟨ε₁, ε₁_pos, le_rfl, fun d hd hds => ?_⟩
  have h8 : ((8 : ℕ) : WithTop ℕ∞) = 8 := by norm_num
  have hs (n : ℕ) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ContDiff ℝ ((8 : ℕ) : WithTop ℕ∞)
        (fun z : Vel × Vel => signedIter d n t z.1 z.2) := by
    rw [h8]; exact signedIter_contDiff hd hds n t ht
  obtain ⟨h1, h2⟩ := slab_limit_regular (E := Vel × Vel) (N := 8)
    (fun n t z => signedIter d n t z.1 z.2) (fun t z => slabSol d t z.1 z.2) hs
    (fun n => signedIter_iteratedFDeriv_continuousOn hd hds n)
    (fun t z => signedIter_zero d t z.1 z.2) (signedIter_factorial hd hds)
    (fun t _ z => signedIter_tendsto hd hds t z.1 z.2)
  refine ⟨fun t ht => ?_, h2⟩
  have := h1 t ht
  rwa [h8] at this

end BoltzmannBlowup.Torus
