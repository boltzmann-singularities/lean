module

public import BoltzmannSoft.Regularity.PhaseSmooth
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform convergence of the mixed phase derivatives

In §2.4 of Theorem 1 (`theo:main`), after `eq:product` (2.8), the
signed iterates have bounds independent of the iteration number.
In moving coordinates, `phase_diff_uniform` proves convergence of the
full sequence of mixed derivatives. The dyadic remainder estimate
allows a common line quotient step for every iterate and the limit on
a compact phase set. This gives joint equicontinuity directly in
`phase_diff_equicontinuous` and the time estimate of the paper in
`phase_diff_time_equicontinuous`, without extracting a subsequence.
-/

@[expose] public section
noncomputable section

open Filter Topology Set
open scoped Uniformity

namespace BoltzmannSoft.Regular

variable {F : ℕ → Field} {g : Field} {T : ℝ} {b : ℕ → Phase → ℝ}

/-- The same pointwise majorant will apply to every iterate and the limit. -/
private def Controlled (G : Field) (T : ℝ) (b : ℕ → Phase → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ l : List Phase, Small l → ∀ z,
    |diff (G t) l z| ≤ b l.length z * (l.map norm).prod

private theorem diff_limit {ι : Type*} {p : Filter ι} {G : ι → Phase → ℝ}
    {f : Phase → ℝ} (hu : ∀ z, Tendsto (fun n => G n z) p (𝓝 (f z)))
    (l : List Phase) (z : Phase) :
    Tendsto (fun n => diff (G n) l z) p (𝓝 (diff f l z)) := by
  induction l generalizing z with
  | nil => exact hu z
  | cons h l ih => exact (ih (z+h)).sub (ih z)

private theorem Controlled.approx (hg : Controlled g T b) {t : ℝ} (ht : t ∈ Icc 0 T)
    (z : Phase) :
    DifferentiableAt ℝ (g t) z ∧ ∀ (h : Phase) (r : ℝ), r ≠ 0 → ‖r • h‖ ≤ 1 →
      dist (lineDeriv ℝ (g t) z h) (quotient (g t) z h r) ≤ b 2 z * |r| * ‖h‖ ^ 2 / 2 := by
  have hs : Small [] := by simp [Small]
  apply derivative_of_increments (A := b 1 z)
  · intro u hu
    simpa only [diff, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using hg t ht [u] (hs.cons hu) z
  · intro u v hu hv
    simpa only [diff, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc] using
      hg t ht [u,v] ((hs.cons hv).cons hu) z

private theorem Controlled.deriv (hg : Controlled g T b) (h : Phase) :
    Controlled (fun t z => lineDeriv ℝ (g t) z h) T (fun j z => b (j+1) z * ‖h‖) := by
  intro t ht l hs z
  let Q := fun (r : ℝ) (w : Phase) => quotient (g t) w h r
  have hq (w : Phase) : Tendsto (fun r => Q r w) (𝓝[≠] 0) (𝓝 (lineDeriv ℝ (g t) w h)) :=
    ((hg.approx ht w).1.lineDifferentiableAt (v := h)).hasLineDerivAt.tendsto_slope_zero
  refine le_of_tendsto (diff_limit hq l z).abs ?_
  filter_upwards [eventually_short_step h, eventually_mem_nhdsWithin] with r hr hn
  have hne : r ≠ 0 := hn
  have hi := hg t ht ((r • h) :: l) (hs.cons hr) z
  rw [List.length_cons, List.map_cons, List.prod_cons, norm_smul, Real.norm_eq_abs] at hi
  unfold Q quotient
  rw [diff_const_mul, diff_cons, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
  exact hi.trans_eq (by ring)

private theorem Controlled.mixed (hg : Controlled g T b) (l : List Phase) :
    Controlled (fun t => InitialChain.mixed (g t) l) T
      (fun j z => b (l.length + j) z * (l.map norm).prod) := by
  induction l with
  | nil => simpa only [InitialChain.mixed, List.length_nil, zero_add, List.map_nil,
      List.prod_nil, mul_one] using hg
  | cons h l ih =>
    simpa only [InitialChain.mixed, List.length_cons, List.map_cons, List.prod_cons,
      Nat.add_right_comm l.length 1, ← Nat.add_assoc, mul_assoc, mul_comm (l.map norm).prod]
      using ih.deriv h

private theorem quotient_uniform
    (hu : ∀ K : Set Phase, IsCompact K → TendstoUniformlyOn
      (fun n (p : ℝ × Phase) => F n p.1 p.2) (fun p => g p.1 p.2) atTop (Icc 0 T ×ˢ K))
    (h : Phase) (r : ℝ) {K : Set Phase} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (p : ℝ × Phase) => quotient (F n p.1) p.2 h r)
      (fun p => quotient (g p.1) p.2 h r) atTop (Icc 0 T ×ˢ K) := by
  let σ := fun z : Phase => z + r • h
  have hσ : Continuous σ := continuous_id.add continuous_const
  have hx := (hu (σ '' K) (hK.image hσ)).comp (fun p : ℝ × Phase => (p.1, σ p.2))
  have hs := hx.mono (s' := Icc 0 T ×ˢ K)
    (fun _ hp => ⟨hp.1, mem_image_of_mem σ hp.2⟩)
  exact (@Real.uniformContinuous_const_mul r⁻¹).comp_tendstoUniformlyOn (hs.sub (hu K hK))

private theorem deriv_uniform (hF : ∀ n, Controlled (F n) T b) (hg : Controlled g T b)
    (hb : Continuous (b 2))
    (hu : ∀ K : Set Phase, IsCompact K → TendstoUniformlyOn
      (fun n (p : ℝ × Phase) => F n p.1 p.2) (fun p => g p.1 p.2) atTop (Icc 0 T ×ˢ K))
    (h : Phase) {K : Set Phase} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (p : ℝ × Phase) => lineDeriv ℝ (F n p.1) p.2 h)
      (fun p => lineDeriv ℝ (g p.1) p.2 h) atTop (Icc 0 T ×ˢ K) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ := hK.bddAbove_image hb.continuousOn
  have hzero : Tendsto (fun r : ℝ => M * |r| * ‖h‖ ^ 2 / 2) (𝓝[≠] 0) (𝓝 0) := by
    have hl : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((hl.abs.const_mul M).mul_const (‖h‖ ^ 2)).div_const 2)
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨r,hr,hh,hn⟩ := ((hzero.eventually_lt_const hε').and
    ((eventually_short_step h).and eventually_mem_nhdsWithin)).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (quotient_uniform hu h r hK) _ hε'] with n hn'
  intro p hp
  have ha (G : Field) (hG : Controlled G T b) :
      dist (lineDeriv ℝ (G p.1) p.2 h) (quotient (G p.1) p.2 h r) < ε / 3 := by
    refine ((hG.approx hp.1 p.2).2 h r hn hh).trans_lt (lt_of_le_of_lt ?_ hr)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ hp.2)) (abs_nonneg _))
      (sq_nonneg _)) (by norm_num)
  exact (dist_triangle4_right _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (ha g hg) (ha (F n) (hF n))) (hn' p hp)).trans_eq (by ring))

private theorem equicontinuous_of_uniform {X : Type*} [UniformSpace X]
    {u : ℕ → X → ℝ} {v : X → ℝ} {S : Set X}
    (hc : ∀ n, UniformContinuousOn (u n) S) (hu : TendstoUniformlyOn u v atTop S) :
    UniformEquicontinuousOn u S := by
  refine Metric.uniformity_basis_dist.uniformEquicontinuousOn_iff_right.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu _ hε')
  have head : ∀ᶠ p : X × X in 𝓤 X ⊓ 𝓟 (S ×ˢ S), ∀ n ∈ Iio N,
      dist (u n p.1) (u n p.2) < ε :=
    (eventually_all_finite (finite_lt_nat N)).mpr fun n _ => hc n (Metric.dist_mem_uniformity hε)
  have hv := hu.uniformContinuousOn (Frequently.of_forall hc)
  have tail : ∀ᶠ p : X × X in 𝓤 X ⊓ 𝓟 (S ×ˢ S), dist (v p.1) (v p.2) < ε / 3 :=
    hv (Metric.dist_mem_uniformity hε')
  filter_upwards [head, tail, mem_inf_of_right (mem_principal_self (S ×ˢ S))] with p hp hvp hs
  intro n
  rcases lt_or_ge n N with hn | hn
  · exact hp n hn
  · exact (dist_triangle4_left _ _ _ _).trans_lt
      ((add_lt_add hvp (add_lt_add (hN n hn p.1 hs.1) (hN n hn p.2 hs.2))).trans_eq (by ring))

/-- For a family with common finite difference bounds, the same constants
control arbitrary directional derivatives, with the product of the norms
of the directions. -/
theorem uniform_mixed_bound {ι : Type*} {k : Kernel} {G : ι → Field}
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ι, ∀ t ∈ Icc 0 T,
      ∀ l : List Phase, l.length = j → Small l → ∀ z : Phase, |diff (G n t) l z| ≤
        C * (l.map norm).prod * Z k j (1/2) z) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ι, ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
      |InitialChain.mixed (G n t) l z| ≤ C * (l.map norm).prod * Z k j (1/2) z := by
  choose C hC h using hb
  let B := fun (j : ℕ) (z : Phase) => C j * Z k j (1/2) z
  have hG (n : ι) : Controlled (G n) T B := by
    intro t ht l hs z
    exact (h l.length n t ht l rfl hs z).trans_eq (by unfold B; ring)
  refine ⟨C j,hC j,fun n t ht l hl z => ?_⟩
  have hh := (hG n).mixed l t ht [] (by simp [Small]) z
  simp only [diff,List.length_nil,add_zero,List.map_nil,List.prod_nil,mul_one,hl,B] at hh
  exact hh.trans_eq (by ring)

variable {k : Kernel}

variable (hc : ∀ n, ContinuousOn (fun p : ℝ × Phase => F n p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu : TendstoUniformlyOn (fun n (p : ℝ × Phase) => F n p.1 p.2)
      (fun p => g p.1 p.2) atTop (Icc 0 T ×ˢ univ))
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      ∀ l : List Phase, l.length = j → Small l → ∀ z : Phase, |diff (F n t) l z| ≤
        C * (l.map norm).prod * Z k j (1/2) z)

include hu hb in
/-- At every point of the slab the uniform phase estimates pass to
the limit of the iteration with the very same majorants. -/
theorem phase_diff_limit_bounds : PhaseBounds k g T 0 := by
  intro j
  obtain ⟨C,hC,h⟩ := hb j
  rw [zero_add]
  refine ⟨C,hC,fun t ht l hl hs z => ?_⟩
  have hlim (w : Phase) : Tendsto (fun n => F n t w) atTop (𝓝 (g t w)) :=
    hu.tendsto_at (x := (t,w)) ⟨ht,mem_univ _⟩
  exact le_of_tendsto (diff_limit hlim l z).abs (Eventually.of_forall fun n => h n t ht l hl hs z)

include hu hb in
/-- Uniform mixed-increment bounds upgrade convergence of the fields to convergence
of each mixed phase derivative, uniform on compact phase sets and the entire slab. -/
theorem phase_diff_uniform (l : List Phase) {K : Set Phase} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (p : ℝ × Phase) => InitialChain.mixed (F n p.1) l p.2)
      (fun p => InitialChain.mixed (g p.1) l p.2) atTop (Icc 0 T ×ˢ K) := by
  choose C _ hC using hb
  let B := fun (j : ℕ) (z : Phase) => C j * Z k j (1/2) z
  have hB (j : ℕ) : Continuous (B j) := continuous_const.mul (continuous_Z k j _)
  have hF (n : ℕ) : Controlled (F n) T B := by
    intro t ht l hs z
    exact (hC l.length n t ht l rfl hs z).trans_eq (by unfold B; ring)
  have hg : Controlled g T B := by
    intro t ht l hs z
    have ht' (w : Phase) : Tendsto (fun n => F n t w) atTop (𝓝 (g t w)) :=
      hu.tendsto_at (x := (t,w)) ⟨ht,mem_univ _⟩
    exact le_of_tendsto (diff_limit ht' l z).abs
      (Eventually.of_forall fun n => hF n t ht l hs z)
  induction l generalizing K with
  | nil => exact hu.mono (prod_mono Subset.rfl (subset_univ K))
  | cons h l ih =>
    exact deriv_uniform (fun n => (hF n).mixed l) (hg.mixed l)
      ((hB _).mul continuous_const) (fun _ hL => ih hL) h hK

include hc hu hb in
/-- The mixed phase derivatives are jointly uniformly equicontinuous on every
compact cylinder. In particular, their time modulus is uniform in the iteration
number and phase point on such a cylinder, including at both time endpoints. -/
theorem phase_diff_equicontinuous (l : List Phase) {K : Set Phase} (hK : IsCompact K) :
    UniformEquicontinuousOn
      (fun n (p : ℝ × Phase) => InitialChain.mixed (F n p.1) l p.2) (Icc 0 T ×ˢ K) := by
  refine equicontinuous_of_uniform ?_ (phase_diff_uniform hu hb l hK)
  intro n
  refine (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous ?_
  have hm := phase_diff_smooth (k := k) (hc n) (fun j => ?_) l
  · exact hm.1.mono (prod_mono Subset.rfl (subset_univ K))
  · obtain ⟨C,hC,h⟩ := hb j
    exact ⟨C,hC,h n⟩

include hc hu hb in
/-- On a compact phase set a single time step works for the chosen mixed
derivative at all phase points and for every iterate, as in §2.4. -/
theorem phase_diff_time_equicontinuous (l : List Phase) {K : Set Phase} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s-t| < δ → ∀ n : ℕ, ∀ z ∈ K,
      |InitialChain.mixed (F n s) l z - InitialChain.mixed (F n t) l z| < ε := by
  have he := phase_diff_equicontinuous hc hu hb l hK _ (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_uniformity_dist.mp (mem_inf_principal.mp he)
  refine ⟨δ,hδ,fun s hs t ht hst n z hz => ?_⟩
  have hd' : dist (s,z) (t,z) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq] using And.intro hst hδ
  rw [← Real.dist_eq]
  exact hd hd' ⟨⟨hs,hz⟩,⟨ht,hz⟩⟩ n

end BoltzmannSoft.Regular
