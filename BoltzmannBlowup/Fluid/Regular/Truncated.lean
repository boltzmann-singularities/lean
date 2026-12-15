module

public import BoltzmannBlowup.Fluid.Regular.Contraction
public import BoltzmannBlowup.Fluid.Regular.Primitive
public import BoltzmannBlowup.Fluid.Regular.Source

/-!
# Construction of the truncated characteristic solution

The local construction of §2, `sec:regular`, is implemented with a
globally Lipschitz truncation. An exponential time weight yields a single
Picard iteration on the whole interval. The truncation is removed below
using a bound independent of its upper endpoint.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace BoltzmannBlowup.Fluid.Regular

/-- The right hand side of the equation after clamping its inputs. -/
def truncatedSource (ε B t : ℝ) (F : Phase → ℝ) (z : Phase) : ℝ :=
  source ε t (fun w => clip B (F w)) z

/-- A continuous solution of the truncated integral equation. -/
structure Truncated (ε T B : ℝ) (d : Phase → ℝ) (H : Material) : Prop where
  /-- Continuous dependence on the initial phase point. -/
  cont : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ)
  /-- Characteristic integral equation. -/
  equation : ∀ t ∈ Icc 0 T, ∀ z, H t z = d z + ∫ s in Icc 0 t,
    truncatedSource ε B s (H s) z

variable {ε T B : ℝ} {d : Phase → ℝ} {H : Material}

/-- The truncated source of a continuous material field is continuous. -/
theorem continuousOn_truncatedSource (hB : 0 ≤ B)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ)) (ε : ℝ) (z : Phase) :
    ContinuousOn (fun t => truncatedSource ε B t (H t) z) (Icc 0 T) := by
  refine continuousOn_source_time (H := fun t w => clip B (H t w))
    ε z ?_ (fun _ _ _ => clip_abs hB _)
  exact (hc.sup continuousOn_const).inf continuousOn_const

/-- In the exponential time weight, integration of the truncated source
contracts the distance between two candidate fields by a factor of two. -/
theorem truncatedIntegral_change {D : ℝ} {F G : Material} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hd : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (h : ∀ s ∈ Icc 0 T, ∀ w, |F s w - G s w| ≤ D * Real.exp (2 * sourceLip ε B * s))
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    |(∫ s in Icc 0 t, truncatedSource ε B s (F s) z) -
      ∫ s in Icc 0 t, truncatedSource ε B s (G s) z| ≤
        D / 2 * Real.exp (2 * sourceLip ε B * t) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  rw [← integral_sub ((continuousOn_truncatedSource hB hc ε z).mono hsub).integrableOn_Icc
    ((continuousOn_truncatedSource hB hd ε z).mono hsub).integrableOn_Icc]
  refine integral_exp_bound hD ht.1 (fun s hs => ?_)
  exact source_change
    (((continuous_slice hc (hsub hs)).max continuous_const).min continuous_const)
    (((continuous_slice hd (hsub hs)).max continuous_const).min continuous_const)
    (fun _ => clip_abs hB _) (fun _ => clip_abs hB _)
    (fun w => (clip_change ..).trans (h s (hsub hs) w)) ε s z

/-- The solution takes the prescribed initial value. -/
theorem Truncated.initial (h : Truncated ε T B d H) (hT : 0 ≤ T) : H 0 = d := by
  funext z
  simpa using h.equation 0 ⟨le_rfl,hT⟩ z

/-- The differential equation along the free line, on the closed slab. -/
theorem Truncated.deriv (h : Truncated ε T B d H) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    HasDerivWithinAt (fun s => H s z) (truncatedSource ε B t (H t) z) (Icc 0 T) t :=
  ((derivWithin_timeIntegral (continuousOn_truncatedSource hB h.cont ε z) ht).const_add
    (d z)).congr (fun s hs => h.equation s hs z) (h.equation t ht z)

private abbrev Domain := ℝ × ℝ × Phase

private def slab (A : Set ℝ) (T : ℝ) : Set Domain := A ×ˢ Icc 0 T ×ˢ univ

private def update (ε B : ℝ) (u : ℝ → Phase → ℝ) (f : Domain → ℝ) (p : Domain) : ℝ :=
  u p.1 p.2.2 + ∫ s in Icc 0 p.2.1, truncatedSource ε B s (fun w => f (p.1,s,w)) p.2.2

private theorem update_cont {A : Set ℝ} {u : ℝ → Phase → ℝ} (ε : ℝ)
    (hB : 0 ≤ B) (hu : ContinuousOn (Function.uncurry u) (A ×ˢ univ))
    (f : Domain → ℝ) (hf : ContinuousOn f (slab A T)) :
    ContinuousOn (update ε B u f) (slab A T) := by
  have h₀ : ContinuousOn (fun p : Domain => u p.1 p.2.2) (slab A T) :=
    hu.comp (s := slab A T) (f := fun p : Domain => (p.1,p.2.2)) (by fun_prop) (fun _ hp => ⟨hp.1,mem_univ _⟩)
  let g (p : Domain) (s : ℝ) := truncatedSource ε B s (fun w => f (p.1,s,w)) p.2.2
  let S := slab A T ×ˢ Icc (0 : ℝ) T
  let H (p : Domain × ℝ) (w : Phase) := clip B (f (p.1.1,p.2,w))
  have h₁ : ContinuousOn (Function.uncurry H) (S ×ˢ univ) := by
    have h : ContinuousOn (fun p : (Domain × ℝ) × Phase => f (p.1.1.1,p.1.2,p.2))
        (S ×ˢ univ) :=
      hf.comp (s := S ×ˢ univ)
        (f := fun p : (Domain × ℝ) × Phase => (p.1.1.1,p.1.2,p.2))
        (by fun_prop) (fun _ hp => ⟨hp.1.1.1,hp.1.2,hp.2⟩)
    exact (h.sup continuousOn_const).inf continuousOn_const
  have h₂ : ContinuousOn (Function.uncurry g) S :=
    continuousOn_source (u := Prod.snd) (Z := fun p : Domain × ℝ => p.1.2.2)
      (H := H) (B := B) ε h₁ (by fun_prop) (by fun_prop) (fun _ _ _ => clip_abs hB _)
  have h₃ (p : Domain) (_ : p ∈ slab A T) (s : ℝ) (_ : s ∈ Icc 0 T) :
      |g p s| ≤ sourceCeiling ε B :=
    source_bound (F := H (p,s)) (fun _ => clip_abs hB _) ε s p.2.2
  exact h₀.add (continuousOn_timeIntegral (S := slab A T) (f := g)
    (t := fun p : Domain => p.2.1) (T := T) (by fun_prop) (fun _ hp => hp.2.1) h₂ h₃)

private theorem cont_parameter {A : Set ℝ} {f : Domain → ℝ}
    (hf : ContinuousOn f (slab A T)) {a : ℝ} (ha : a ∈ A) :
    ContinuousOn (fun p : ℝ × Phase => f (a,p)) (Icc 0 T ×ˢ univ) :=
  hf.comp (f := fun p : ℝ × Phase => (a,p)) (s := Icc 0 T ×ˢ univ)
    (by fun_prop) (fun _ hp => ⟨ha,hp⟩)

/-- Joint existence over a family of data with a common bound. The time
of existence is arbitrary for the truncated equation. -/
theorem truncated_solution {A : Set ℝ} {u : ℝ → Phase → ℝ} {D : ℝ} (ε T : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hu : ContinuousOn (Function.uncurry u) (A ×ˢ univ))
    (hb : ∀ a ∈ A, ∀ z, |u a z| ≤ D) :
    ∃ F : ℝ → Material,
      ContinuousOn (fun p : ℝ × ℝ × Phase => F p.1 p.2.1 p.2.2) (A ×ˢ Icc 0 T ×ˢ univ) ∧
      ∀ a ∈ A, Truncated ε T B (u a) (F a) := by
  let W : Domain → ℝ := fun p => Real.exp (2 * sourceLip ε B * p.2.1)
  have hi (p : Domain) (hp : p ∈ slab A T) : |update ε B u 0 p| ≤ D * W p := by
    have he : 1 ≤ W p := Real.one_le_exp_iff.mpr
      (mul_nonneg (mul_nonneg (by norm_num) (sourceLip_nonneg ε hB)) hp.2.1.1)
    have hzero (s : ℝ) (z : Phase) : truncatedSource ε B s 0 z = 0 := by
      simp only [truncatedSource,source,fibre,Γ,gammaTerm_self,QplusTerm,Pi.zero_apply,
        clip_eq (show (0 : ℝ) ∈ Icc 0 B from ⟨le_rfl,hB⟩)]
      simp
    change |u p.1 p.2.2 + ∫ s in Icc 0 p.2.1, truncatedSource ε B s 0 p.2.2| ≤ _
    simp only [hzero,integral_zero, add_zero]
    exact (hb _ hp.1 _).trans (le_mul_of_one_le_right hD he)
  have ht (f g : Domain → ℝ) (hf : ContinuousOn f (slab A T))
      (hg : ContinuousOn g (slab A T)) (R : ℝ) (hR : 0 ≤ R)
      (h : ∀ x ∈ slab A T, |f x - g x| ≤ R * W x)
      (p : Domain) (hp : p ∈ slab A T) :
      |update ε B u f p - update ε B u g p| ≤ R / 2 * W p := by
    rw [update,update,add_sub_add_left_eq_sub]
    exact truncatedIntegral_change
      (F := fun s w => f (p.1,s,w)) (G := fun s w => g (p.1,s,w)) (ε := ε)
      hB hR (cont_parameter hf hp.1) (cont_parameter hg hp.1)
      (fun s hs w => h (p.1,s,w) ⟨hp.1,hs,mem_univ _⟩) hp.2.1 p.2.2
  obtain ⟨f,hf,he,_⟩ := weighted_fixed_point (S := slab A T) (W := W) hD
    (fun _ _ => (Real.exp_pos _).le) (by unfold W; fun_prop)
    (update ε B u) (update_cont ε hB hu) hi ht
  exact ⟨fun a t z => f (a,t,z),hf,fun a ha =>
    ⟨cont_parameter hf ha,fun t ht z => (he (show (a,t,z) ∈ slab A T from
      ⟨ha,ht,mem_univ _⟩)).symm⟩⟩

end BoltzmannBlowup.Fluid.Regular
