module

public import BoltzmannBlowup.Fluid.WeakNS.Interior

/-!
# Tests on the whole open time interval

In the distributional formulation of `eq:NS`, every compact interior
test fits in a shorter time interval. The global test identities and
all their restrictions are equivalent, even when the Sobolev norms
are unbounded as the terminal time is approached.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.WeakNS

open Pressure

variable {S T ν : ℝ} {u : Field} {φ : Scalar} {W : Idx → Scalar}

/-- A test on a shorter interval is admissible on the longer one. -/
theorem Interior.mono (h : Interior S φ) (hst : S ≤ T) : Interior T φ :=
  ⟨h.smooth,h.compact,h.inside.trans (prod_mono (Ioo_subset_Ioo le_rfl hst) Subset.rfl)⟩

/-- Compact support allows the terminal time to be decreased. -/
theorem Interior.shorten (h : Interior T φ) (hT : 0 < T) :
    ∃ S ∈ Ioo 0 T, Interior S φ := by
  let K := insert (T/2,(0:Vel)) (tsupport (Function.uncurry φ))
  have hc : IsCompact K := h.compact.isCompact.insert _
  have hi : K ⊆ Ioo 0 T ×ˢ univ :=
    insert_subset ⟨⟨half_pos hT,half_lt_self hT⟩,trivial⟩ h.inside
  have hne : K.Nonempty := ⟨_,mem_insert _ _⟩
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨S,hs,ht⟩ := exists_between (hi hz).1.2
  refine ⟨S,⟨(hi hz).1.1.trans hs,ht⟩,h.smooth,h.compact,fun y hy => ?_⟩
  have he : y.1 ≤ z.1 := hm (show y ∈ K from mem_insert_of_mem _ hy)
  exact ⟨⟨(h.inside hy).1.1,he.trans_lt hs⟩,trivial⟩

private theorem shorten_vector (hT : 0 < T) (hw : ∀ i, Interior T (W i)) :
    ∃ S ∈ Ioo 0 T, ∀ i, Interior S (W i) := by
  choose s hs h using fun i => (hw i).shorten hT
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  exact ⟨s i,hs i,fun j => (h j).mono (hi j (Finset.mem_univ _))⟩

private theorem div_support (h : Interior S φ) (u : Field) :
    Function.support (fun t => pairing (value u t) (fun i => D i (φ t))) ⊆ Icc 0 S := by
  intro t ht
  by_contra hn
  have hh : t ∉ Ioo 0 S := fun h => hn (Ioo_subset_Icc_self h)
  have he : φ t = 0 := funext (h.outside hh)
  exact ht (by simp [pairing,pair,he,D,Regular.xDeriv])

private theorem mom_support (h : ∀ i, Interior S (W i)) (ν : ℝ) (u : Field) :
    Function.support (fun t => pairing (value u t) (fun i => dt (W i) t) +
      action ν (value u t) (fun i => W i t)) ⊆ Icc 0 S := by
  intro t ht
  by_contra hn
  have hh : t ∉ Ioo 0 S := fun h => hn (Ioo_subset_Icc_self h)
  have he (i) : W i t = 0 := funext ((h i).outside hh)
  have hd (i) : dt (W i) t = 0 := funext ((h i).time.outside hh)
  exact ht (by simp [pairing,action,pair,he,hd,lap_zero,D,Regular.xDeriv])

private theorem extend {f : ℝ → ℝ} (hf : Function.support f ⊆ Icc 0 S) (hst : S ≤ T) :
    (∫ t in Icc 0 T, f t) = ∫ t in Icc 0 S, f t := by
  have he (s : ℝ) (hs : S ≤ s) : (∫ t in Icc 0 s, f t) = ∫ t, f t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      Function.notMem_support.mp fun hm => ht (Icc_subset_Icc le_rfl hs (hf hm))
  exact (he T hst).trans (he S le_rfl).symm

/-- Restriction of the distributional identities. -/
theorem Laws.mono (h : Laws ν T u) (hst : S ≤ T) : Laws ν S u := by
  constructor
  · intro φ hφ
    exact (extend (div_support hφ u) hst).symm.trans (h.divergence φ (hφ.mono hst))
  · intro W hw hd
    exact (extend (mom_support hw ν u) hst).symm.trans
      (h.momentum W (fun i => (hw i).mono hst) hd)

/-- Distributional equations on the whole open domain are equivalent
to those on all strictly shorter intervals. -/
theorem laws_iff_local (hT : 0 < T) :
    Laws ν T u ↔ ∀ S ∈ Ioo 0 T, Laws ν S u := by
  refine ⟨fun h _ hs => h.mono hs.2.le,fun hl => ⟨?_,?_⟩⟩
  · intro φ hφ
    obtain ⟨S,hs,h⟩ := hφ.shorten hT
    exact (extend (div_support h u) hs.2.le).trans ((hl S hs).divergence _ h)
  · intro W hw hd
    obtain ⟨S,hs,h⟩ := shorten_vector hT hw
    exact (extend (mom_support h ν u) hs.2.le).trans ((hl S hs).momentum W h hd)

/-- Absolute integrability of the full time test for divergence,
under only local bounds on the Sobolev path. -/
theorem full_divergence_integrable (hT : 0 < T)
    (hu : ∀ S ∈ Ioo 0 T, ∀ i, SobolevSlab S (component u i)) (hφ : Interior T φ) :
    Integrable (fun t => pairing (value u t) (fun i => D i (φ t))) := by
  obtain ⟨S,hs,h⟩ := hφ.shorten hT
  exact (integrableOn_iff_integrable_of_support_subset (div_support h u)).mp
    (divergence_integrable hs.1.le (hu S hs) h)

/-- Absolute integrability of the full time test for momentum,
under only local bounds on the Sobolev path. -/
theorem full_momentum_integrable (hT : 0 < T)
    (hu : ∀ S ∈ Ioo 0 T, ∀ i, SobolevSlab S (component u i))
    (hw : ∀ i, Interior T (W i)) (ν : ℝ) :
    Integrable (fun t => pairing (value u t) (fun i => dt (W i) t) +
      action ν (value u t) (fun i => W i t)) := by
  obtain ⟨S,hs,h⟩ := shorten_vector hT hw
  exact (integrableOn_iff_integrable_of_support_subset (mom_support h ν u)).mp
    (momentum_integrable hs.1.le (hu S hs) h ν)

end BoltzmannBlowup.Fluid.WeakNS
