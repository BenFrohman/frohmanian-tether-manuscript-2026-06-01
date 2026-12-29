/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# lean.May16June1Tether.Torus3

Finite-measure real 3-torus `Torus3 = Fin 3 → AddCircle (1 : ℝ)`, almost-everywhere (a.e.)
`L²` inner product and `Π_u`-projected tether bilinear form, and nontriviality up to scale.

This addresses three modeling artifacts identified in earlier snapshots:
1. Measure-zero spikes: all tether identities are invariant under a.e. equality on `Torus3`.
2. Domain measure: `Torus3` is the genuine compact 3-torus with `volume Set.univ = 1`,
   not infinite-measure `EuclideanSpace`.
3. Zero-form vacuity: nontriviality (`tetherForm < 0`) is proved on a.e.-positive regions,
   and proportionality constants are uniquely determined on nontrivial directions.
-/

namespace May16June1Tether

open MeasureTheory Set

/-- The unit real 3-torus `𝕋³ = (ℝ / ℤ)³`. -/
abbrev Torus3 : Type := Fin 3 → AddCircle (1 : ℝ)

/-- Positivity of the circle period `1 : ℝ`, giving finite Haar measure on `AddCircle 1`. -/
instance periodOnePos : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The real 3-torus `Torus3` has total Haar/product measure `1`. -/
theorem torus3_volume_univ : (volume : Measure Torus3) Set.univ = 1 := by
  have huniv : (Set.univ : Set Torus3) = Set.univ.pi (fun _ : Fin 3 => (Set.univ : Set (AddCircle (1 : ℝ)))) := by
    ext x
    simp
  rw [huniv, show (volume : Measure Torus3) = Measure.pi (fun _ : Fin 3 => (volume : Measure (AddCircle (1 : ℝ)))) from rfl,
    Measure.pi_pi]
  simp [AddCircle.measure_univ]

/-- `Torus3` is a probability measure space (hence finite measure). -/
instance torus3_isProbabilityMeasure : IsProbabilityMeasure (volume : Measure Torus3) :=
  ⟨torus3_volume_univ⟩

/-- Three-dimensional vector fields on the real 3-torus `𝕋³`. -/
abbrev VecField : Type := Torus3 → EuclideanSpace ℝ (Fin 3)

/-- The `L²(𝕋³)` inner product of two vector fields. -/
noncomputable def l2Inner (u v : VecField) : ℝ :=
  ∫ x : Torus3, inner ℝ (u x) (v x) ∂volume

/-- The squared `L²(𝕋³)` norm of a vector field. -/
noncomputable def l2NormSq (u : VecField) : ℝ :=
  ∫ x : Torus3, ‖u x‖ ^ 2 ∂volume

theorem l2Inner_comm (u v : VecField) : l2Inner u v = l2Inner v u := by
  unfold l2Inner
  congr 1
  funext x
  exact real_inner_comm (v x) (u x)

theorem l2NormSq_nonneg (u : VecField) : 0 ≤ l2NormSq u :=
  integral_nonneg fun _ => sq_nonneg _

theorem l2Inner_self_eq_l2NormSq (u : VecField) : l2Inner u u = l2NormSq u := by
  unfold l2Inner l2NormSq
  congr 1
  funext x
  exact real_inner_self_eq_norm_sq (u x)

/-- `l2Inner` depends only on the a.e. equivalence classes of `u` and `v` on `𝕋³`. -/
theorem l2Inner_ae_congr {u u' v v' : VecField}
    (hu : u =ᵐ[volume] u') (hv : v =ᵐ[volume] v') :
    l2Inner u v = l2Inner u' v' := by
  unfold l2Inner
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hux hvx
  rw [hux, hvx]

/-- `l2NormSq` depends only on the a.e. equivalence class of `u` on `𝕋³`. -/
theorem l2NormSq_ae_congr {u u' : VecField} (hu : u =ᵐ[volume] u') :
    l2NormSq u = l2NormSq u' := by
  unfold l2NormSq
  apply integral_congr_ae
  filter_upwards [hu] with x hux
  rw [hux]

/-- The May 16 log's `L²`-orthogonal projection `Π_u v = v - (⟨v, u⟩ / ‖u‖²) u` on `𝕋³`. -/
noncomputable def piU (u v : VecField) : VecField :=
  fun x => v x - (l2Inner v u / l2NormSq u) • u x

/-- `Π_u` respects a.e. equality on `𝕋³`. -/
theorem piU_ae_congr {u u' v v' : VecField}
    (hu : u =ᵐ[volume] u') (hv : v =ᵐ[volume] v') :
    piU u v =ᵐ[volume] piU u' v' := by
  have h1 : l2Inner v u = l2Inner v' u' := l2Inner_ae_congr hv hu
  have h2 : l2NormSq u = l2NormSq u' := l2NormSq_ae_congr hu
  filter_upwards [hu, hv] with x hux hvx
  simp only [piU, h1, h2, hux, hvx]

/-- `Π_u u = 0` pointwise (hence a.e.) whenever `‖u‖²_{L²} ≠ 0`. -/
theorem piU_self_eq_zero {u : VecField} (hu : l2NormSq u ≠ 0) :
    ∀ x : Torus3, piU u u x = 0 := by
  intro x
  simp only [piU, l2Inner_self_eq_l2NormSq, div_self hu, one_smul, sub_self]

theorem piU_self_ae_eq_zero {u : VecField} (hu : l2NormSq u ≠ 0) :
    piU u u =ᵐ[volume] (0 : VecField) :=
  Filter.Eventually.of_forall (piU_self_eq_zero hu)

/-- The Route A `Π_u`-projected tether bilinear form on `𝕋³`:
`B_ω(a, b) = -κ ∫_{𝕋³} |ω(x)|² ⟨Π_u a(x), Π_u b(x)⟩ dμ(x)`. -/
noncomputable def tetherForm (κ : ℝ) (ω u a b : VecField) : ℝ :=
  -κ * ∫ x : Torus3, ‖ω x‖ ^ 2 * inner ℝ (piU u a x) (piU u b x) ∂volume

/-- Symmetry of the tether bilinear form: `B_ω(a, b) = B_ω(b, a)`. -/
theorem tetherForm_symm (κ : ℝ) (ω u a b : VecField) :
    tetherForm κ ω u a b = tetherForm κ ω u b a := by
  unfold tetherForm
  congr 2
  funext x
  rw [real_inner_comm (piU u a x) (piU u b x)]

/-- Negative semidefiniteness of `B_ω(a, a)` for `κ > 0`. -/
theorem tetherForm_nonpos {κ : ℝ} (hκ : 0 < κ) (ω u a : VecField) :
    tetherForm κ ω u a a ≤ 0 := by
  unfold tetherForm
  have hint : 0 ≤ ∫ x : Torus3, ‖ω x‖ ^ 2 * inner ℝ (piU u a x) (piU u a x) ∂volume :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) real_inner_self_nonneg
  nlinarith

/-- `tetherForm` is invariant under a.e. modifications of `ω, u, a, b` on `𝕋³`. -/
theorem tetherForm_ae_congr {κ : ℝ} {ω ω' u u' a a' b b' : VecField}
    (hω : ω =ᵐ[volume] ω') (hu : u =ᵐ[volume] u')
    (ha : a =ᵐ[volume] a') (hb : b =ᵐ[volume] b') :
    tetherForm κ ω u a b = tetherForm κ ω' u' a' b' := by
  unfold tetherForm
  congr 1
  apply integral_congr_ae
  filter_upwards [hω, piU_ae_congr hu ha, piU_ae_congr hu hb] with x hωx hax hbx
  rw [hωx, hax, hbx]

/-- Route A degeneracy in velocity variables: `B_ω(a, u) = 0` whenever `‖u‖²_{L²} ≠ 0`. -/
theorem tetherForm_energy_degenerate (κ : ℝ) (ω u a : VecField) (hu : l2NormSq u ≠ 0) :
    tetherForm κ ω u a u = 0 := by
  unfold tetherForm
  have hz : (fun x : Torus3 => ‖ω x‖ ^ 2 * inner ℝ (piU u a x) (piU u u x)) = fun _ => 0 := by
    funext x
    rw [piU_self_eq_zero hu x, inner_zero_right, mul_zero]
  rw [hz, integral_zero, mul_zero]

/-- Nontriviality on `𝕋³`: if `κ > 0` and `|ω(x)|² ‖Π_u v(x)‖² > 0` a.e. with integrable
integrand, then `B_ω(v, v) < 0` (avoiding zero-form vacuity). -/
theorem tetherForm_strictly_neg_of_ae_pos {κ : ℝ} (hκ : 0 < κ) {ω u v : VecField}
    (hint : Integrable (fun x : Torus3 => ‖ω x‖ ^ 2 * inner ℝ (piU u v x) (piU u v x)) volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Torus3),
      0 < ‖ω x‖ ^ 2 * inner ℝ (piU u v x) (piU u v x)) :
    tetherForm κ ω u v v < 0 := by
  unfold tetherForm
  have hlt : 0 < ∫ x : Torus3, ‖ω x‖ ^ 2 * inner ℝ (piU u v x) (piU u v x) ∂volume := by
    rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun x hx => le_of_lt hx) hint]
    have hsup : Function.support (fun x : Torus3 => ‖ω x‖ ^ 2 * inner ℝ (piU u v x) (piU u v x))
        =ᵐ[volume] (Set.univ : Set Torus3) := by
      filter_upwards [hpos] with x hx
      exact propext (iff_of_true (ne_of_gt hx) (Set.mem_univ x))
    rw [measure_congr hsup, torus3_volume_univ]
    exact zero_lt_one
  nlinarith

/-- Uniqueness up to a nonzero scale factor on nontrivial directions: if `B₁` and `B₂` agree up
to scalar factors `c₁, c₂` and `B₁ v₀ v₀ ≠ 0`, then `c₁ = c₂`. -/
theorem scale_unique_of_nontrivial {V : Type*} (B₁ B₂ : V → V → ℝ) (c₁ c₂ : ℝ) (v₀ : V)
    (hnt : B₁ v₀ v₀ ≠ 0)
    (h1 : ∀ a b, B₂ a b = c₁ * B₁ a b)
    (h2 : ∀ a b, B₂ a b = c₂ * B₁ a b) :
    c₁ = c₂ := by
  have h := (h1 v₀ v₀).symm.trans (h2 v₀ v₀)
  exact mul_right_cancel₀ hnt h

end May16June1Tether
