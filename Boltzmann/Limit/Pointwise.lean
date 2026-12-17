module

public import Boltzmann.Fast.Joint
public import Boltzmann.Main

/-!
# The pointwise form of the Boltzmann equation

For `eq:boltz` (1.1) we express the characteristic derivative in
`ClassicalAt` as the sum of the time derivative and the spatial
derivative in direction v. The argument includes the one-sided
derivatives at the ends of the slab. For Theorem 1 the required
differentiability at the focus follows directly from the mixed
regularity in part (ii) when k is positive.

See `FocusingSolution.pointwise` and `FocusingSolution.pointwise_focus`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Filter Topology

variable {f : Gas} {T t γ : ℝ} {μ : Measure ℝ} {x v : Vel}

/-- On a closed time interval the transport derivative splits into the two
terms of (1.1) if the function is differentiable in time and position at
the velocity in question. -/
theorem hasDerivWithinAt_transport (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hf : DifferentiableWithinAt ℝ (fun z : ℝ × Vel => f z.1 z.2 v)
      (Icc 0 T ×ˢ univ) (t,x)) :
    HasDerivWithinAt (fun a => f a (x + (a - t) • v) v)
      (derivWithin (fun a => f a x v) (Icc 0 T) t + fderiv ℝ (fun y => f t y v) x v)
      (Icc 0 T) t := by
  let D := fderivWithin ℝ (fun z : ℝ × Vel => f z.1 z.2 v) (Icc 0 T ×ˢ univ) (t, x)
  have hd := hf.hasFDerivWithinAt
  have ht' : derivWithin (fun a => f a x v) (Icc 0 T) t = D (1, 0) := by
    have h₀ := ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt (s := Icc 0 T)
    have h := hd.comp_hasDerivWithinAt_of_eq t h₀ (fun _ ha => ⟨ha, mem_univ _⟩) rfl
    exact h.derivWithin (uniqueDiffOn_Icc hT t ht)
  have hx : fderiv ℝ (fun y => f t y v) x v = D (0, v) :=
    DFunLike.congr_fun (hd.comp_hasFDerivAt (t := Icc 0 T ×ˢ univ) x (hasFDerivAt_prodMk_right t x)
      (Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩)).fderiv v
  have h₁ : HasDerivAt (fun a => x + (a - t) • v) v t := by
    simpa using (((hasDerivAt_id' t).sub_const t).smul_const v).const_add x
  have h₂ := hd.comp_hasDerivWithinAt_of_eq t
    (((hasDerivAt_id' t).prodMk h₁).hasDerivWithinAt (s := Icc 0 T))
    (fun _ ha => ⟨ha, mem_univ _⟩) (by simp)
  rw [ht', hx, ← map_add, show ((1 : ℝ), (0 : Vel)) + (0, v) = (1, v) by simp]
  exact h₂

/-- Equivalence of the characteristic formulation and (1.1), with the
same angular truncation in both cases. -/
theorem ClassicalAt.iff_pointwise (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hf : DifferentiableWithinAt ℝ (fun z : ℝ × Vel => f z.1 z.2 v)
      (Icc 0 T ×ˢ univ) (t,x)) :
    ClassicalAt γ μ f T t x v ↔
      HasCollision γ μ (f t x) v (Boltzmann.collision γ μ (f t x) (f t x) v) ∧
      derivWithin (fun a => f a x v) (Icc 0 T) t + fderiv ℝ (fun y => f t y v) x v =
        Boltzmann.collision γ μ (f t x) (f t x) v := by
  have hd := hasDerivWithinAt_transport hT ht hf
  have hu := uniqueDiffOn_Icc hT t ht
  constructor
  · exact fun h => ⟨h.collision, (hd.derivWithin hu).symm.trans (h.transport.derivWithin hu)⟩
  · exact fun h => ⟨h.1, hd.congr_deriv h.2⟩

/-- Mixed regularity of positive time order gives full differentiability
in the seven independent coordinates on the whole slab. -/
theorem PhaseRegular.differentiableOn {k : ℕ} (hf : PhaseRegular k f) (hk : 1 ≤ k) :
    DifferentiableOn ℝ (Fast.jointGas f) (Icc 0 2 ×ˢ univ) := by
  have h₀ := Fast.jets_slabD hf (Nat.zero_le _)
  rw [slabD_zero] at h₀
  have ht : Fast.TimeOn (Icc 0 2) f (slabD 1 f) := by
    intro t ht x v
    rw [slabD, iteratedDerivWithin_one]
    exact ((hf.time x v).differentiableOn (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)) t ht).hasDerivWithinAt
  exact fun _ hz => (ht.jointDerivative h₀ (Fast.jets_slabD hf hk) hz).differentiableWithinAt

private theorem restrict_velocity (h : DifferentiableWithinAt ℝ (Fast.jointGas f)
    (Icc (0:ℝ) 2 ×ˢ univ) (t,x,v)) :
    DifferentiableWithinAt ℝ (fun z : ℝ × Vel => f z.1 z.2 v) (Icc 0 2 ×ˢ univ) (t,x) :=
  h.comp (f := fun z : ℝ × Vel => (z.1, z.2, v)) (t,x) (by fun_prop)
    (fun _ hz => ⟨hz.1, mem_univ _⟩)

/-- Differentiability away from the focus includes both time endpoints. -/
theorem SmoothOffFocus.differentiableWithinAt (hf : SmoothOffFocus f)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1) (x v : Vel) :
    DifferentiableWithinAt ℝ (Fast.jointGas f) (Icc (0:ℝ) 2 ×ˢ univ) (t,x,v) := by
  have hd := hf.differentiableOn (by simp) (t,x,v) ⟨⟨ht,ht'⟩, mem_univ _⟩
  apply hd.mono_of_mem_nhdsWithin
  have h : ∀ᶠ z : ℝ × Vel × Vel in 𝓝 (t,x,v), z.1 ≠ 1 :=
    continuous_fst.continuousAt.eventually_ne ht'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds h] with z hz hz'
  exact ⟨⟨hz.1,hz'⟩, hz.2⟩

variable {p s ε δ c C : ℝ} {N : Bool} {L : AngularLaw s N} {A : ℕ → ℝ}

/-- Theorem 1 in the pointwise form (1.1) at every off-focus time. -/
theorem FocusingSolution.pointwise (h : FocusingSolution p γ s L ε δ c C A f)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1) (x v : Vel) :
    slabD 1 f t x v + fderiv ℝ (fun y => f t y v) x v = Boltzmann.collision γ L.μ (f t x) (f t x) v := by
  have hd := restrict_velocity (h.smooth.differentiableWithinAt ht ht' x v)
  rw [slabD, iteratedDerivWithin_one]
  exact ((ClassicalAt.iff_pointwise (by norm_num) ht hd).mp (h.solves.classical t ht ht' x v)).2

/-- With k positive, (1.1) also holds at the focus, with the ordinary
time derivative there. -/
theorem FocusingSolution.pointwise_focus (h : FocusingSolution p γ s L ε δ c C A f)
    (ha : Additional p γ s L ε f) (hk : 1 ≤ k p γ s) (x v : Vel) :
    timeD 1 f 1 x v + fderiv ℝ (fun y => f 1 y v) x v = Boltzmann.collision γ L.μ (f 1 x) (f 1 x) v := by
  have ht : (1 : ℝ) ∈ Icc 0 2 := by norm_num
  have hd := restrict_velocity (h.regular.differentiableOn hk (1,x,v) ⟨ht, mem_univ _⟩)
  rw [← h.regular.slabD_eq hk (by norm_num : (1 : ℝ) ∈ Ioo 0 2), slabD, iteratedDerivWithin_one]
  exact ((ClassicalAt.iff_pointwise (by norm_num) ht hd).mp (ha.through hk x v)).2

end Boltzmann
