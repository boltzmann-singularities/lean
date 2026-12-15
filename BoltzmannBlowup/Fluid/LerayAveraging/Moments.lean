module

public import BoltzmannBlowup.Fluid.LerayAveraging.Approximate

/-!
# Uniform spatial L² translation continuity of velocity moments

Remark 4 of `sec:conclude`. This is the velocity averaging step of GSR
Appendix B.2 in the form needed after proving short-flight continuity.
The test may be an arbitrary L² function of velocity, and the uniform
bound is local in space and time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging

variable {e : ℕ → ℝ} {H : ℕ → Gas} {ψ φ : Vel → ℝ} {G : Gas} {U R C δ : ℝ}

/-- Space-time translations restricted to the spatial component preserve volume. -/
theorem spatial_preserving (y : Vel) :
    MeasurePreserving (fun z : ST => (z.1, z.2 + y)) volume volume := by
  have he : (fun z : ST => (z.1, z.2 + y)) = fun z => z + (0, y) := by
    funext z
    ext <;> simp
  rw [he]
  exact measurePreserving_add_right volume _

/-- Shifted averages with and without the time cutoff agree on the box. -/
theorem shift_moment_eq (U R : ℝ) (ψ : Vel → ℝ) (G : Gas) (y : Vel) :
    (fun z => shift y (moment U ψ G) z ^ 2) =ᵐ[box U R]
      (fun z => shift y (average ψ G) z ^ 2) := by
  rw [box_eq]
  filter_upwards [ae_restrict_mem (region_compact U R).measurableSet] with z hz
  have ht := (mem_region.mp hz).1
  rw [shift, shift, moment_eq (z := (z.1, z.2 + y)) ht, moment_eq ht]

private theorem shift_moment_sub (hG : SquareBound volume (restrictTime U G) C)
    (hψ : MemLp ψ 2 volume) (hφ : MemLp φ 2 volume) (y : Vel) (R : ℝ) :
    (fun z => (shift y (moment U (fun v => ψ v - φ v) G) z + shift y (moment U φ G) z) ^ 2)
      =ᵐ[box U R] (fun z => shift y (average ψ G) z ^ 2) := by
  have he := moment_sub hG hψ hφ
  refine EventuallyEq.trans ?_ (shift_moment_eq U R ψ G y)
  rw [box_eq]
  apply ae_restrict_of_ae
  filter_upwards [he, (spatial_preserving y).quasiMeasurePreserving.ae he] with z hz hz'
  simp only [shift, hz, hz']
  ring

private theorem combine (hG : SquareBound volume (restrictTime U G) C)
    (hψ : MemLp ψ 2 volume) (hm : Measurable φ) (hC : 0 < C) (hδ : 0 < δ)
    (he : SquareBound volume (fun v => ψ v - φ v) (δ / (16 * C))) {y : Vel}
    (hh : Integrable (fun z => shift y (average φ G) z ^ 2) (box U R) ∧
      (∫ z, shift y (average φ G) z ^ 2 ∂box U R) ≤ δ / 4) :
    Integrable (fun z => shift y (average ψ G) z ^ 2) (box U R) ∧
      (∫ z, shift y (average ψ G) z ^ 2 ∂box U R) ≤ δ := by
  have hφ : MemLp φ 2 volume := by
    convert hψ.sub he.memLp using 1
    funext z
    simp
  have hf := SquareBound.of_int hm hφ.integrable_sq
  have ht := moment_bound hG (by positivity : 0 < (∫ v, φ v ^ 2) + 1)
    (hf.widen (le_add_of_nonneg_right zero_le_one))
  have hm' := shift_moment_eq U R φ G y
  have hs : SquareBound (box U R) (shift y (moment U φ G)) (δ / 4) :=
    ⟨(shift_bound ht y).meas, hh.1.congr hm'.symm, (integral_congr_ae hm').le.trans hh.2⟩
  have hd := shift_bound (moment_bound hG (by positivity : 0 < δ / (16 * C)) he) y
  have hd' : box U R ≤ volume := by rw [box_eq]; exact Measure.restrict_le_self
  have hb := (reduce hd hd').add hs
  have hz := shift_moment_sub hG hψ hφ y R
  exact ⟨hb.int.congr hz, (integral_congr_ae hz).ge.trans (hb.le.trans (by
    field_simp
    linarith))⟩

private theorem spatial_measurable (h : Family e H) (hm : Measurable ψ)
    (hψ : MemLp ψ 2 volume) : Spatial (fun n => average ψ (H n)) := by
  intro U R δ hU hR hδ
  obtain ⟨C, hC, hc⟩ := h.energy U hU
  obtain ⟨V, hv, D, φ, hd, he⟩ := window_approx hm hψ (R + 1)
    (by positivity : 0 < δ / (16 * C))
  filter_upwards [h.spatial_window hU hR hv hd
    (by positivity : 0 < δ / 4)] with y hy n
  exact combine (hc n) hψ hd.measurable hC hδ he (hy n)

/-- Spatial averaging of a measurable sequence, uniform over the scaling parameters
and on every compact space-time box, for every L² velocity test. -/
theorem Family.spatial (h : Family e H) (hψ : MemLp ψ 2 volume) :
    Spatial (fun n => average ψ (H n)) := by
  let φ := hψ.aestronglyMeasurable.mk ψ
  have he : ψ =ᵐ[volume] φ := hψ.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable φ := hψ.aestronglyMeasurable.measurable_mk
  have hh : (fun n => average ψ (H n)) = fun n => average φ (H n) := by
    funext n z
    exact integral_congr_ae (he.mono fun x h => congrArg (· * H n z.1 z.2 x) h)
  rw [hh]
  exact spatial_measurable h hm (hψ.ae_eq he)

end BoltzmannBlowup.Fluid.LerayAveraging
