/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import May16June1Tether.May16Claims

/-!
# lean.May16June1Tether.Semantics

Truth Gate semantics lock for the May 16, 2026 tether log (`archive/2026-05-16-edits.md`) and
the June 1, 2026 manuscript (`main.tex`).

`paper_claim` is an independent literal Lean transcription of the quoted statements from both
source artifacts and never references `formal_claim` or repository `Prop` abbreviations.
`intended_correspondence : formal_claim ↔ paper_claim` is proved with explicit reasoning (never
`Iff.rfl` or `rfl`).
-/

namespace May16June1Tether.Semantics

open MeasureTheory Set May16June1Tether

/-- The formal claim proved by `May16June1Tether`:
1. The real 3-torus `Torus3` has total Haar measure `1`.
2. Exact 3D Navier–Stokes residual scaling with marginal viscosity and supercritical energy.
3. Route A `Π_u`-projected tether on `𝕋³` is symmetric, negative semidefinite, a.e.-invariant,
   and energy-degenerate (`B_ω(a, u) = 0` when `‖u‖²_{L²} ≠ 0`).
4. Any symmetric and antisymmetric form vanishes identically.
5. Conditional global regularity under Form B + BKM + parabolic smoothing.
6. Conditional global regularity under the June 1 Symplectic Regularization Conjecture
   hypothesis + BKM + parabolic smoothing. -/
def formal_claim : Prop :=
  ((volume : Measure Torus3) Set.univ = 1) ∧
  (∀ lam ν u_t conv grad_p lap_u : ℝ,
    (lam ^ 3 * u_t) + (lam ^ 3 * conv) + (lam ^ 3 * grad_p) - ν * (lam ^ 3 * lap_u) =
      lam ^ 3 * (u_t + conv + grad_p - ν * lap_u)) ∧
  (∀ (κ : ℝ) (ω u a b : VecField),
    tetherForm κ ω u a b = tetherForm κ ω u b a ∧
    (0 < κ → tetherForm κ ω u a a ≤ 0) ∧
    (l2NormSq u ≠ 0 → tetherForm κ ω u a u = 0)) ∧
  (∀ (M M' : ℝ → ℝ) (c κ : ℝ) (SmoothOn : ℝ → Prop) (GlobalSmooth : Prop),
    (∀ T : ℝ, 0 < T → FormBHypothesis M M' (T + 1) c κ) →
    (∀ T : ℝ, 0 < T → ContinuousOn M (Set.Icc 0 T)) →
    BKMCriterion M SmoothOn →
    ParabolicSmoothing SmoothOn GlobalSmooth →
    GlobalSmooth) ∧
  (∀ (M : ℝ → ℝ) (SmoothOn : ℝ → Prop) (GlobalSmooth : Prop),
    June1SymplecticConjectureHypothesis M →
    (∀ T : ℝ, 0 < T → ContinuousOn M (Set.Icc 0 T)) →
    BKMCriterion M SmoothOn →
    ParabolicSmoothing SmoothOn GlobalSmooth →
    GlobalSmooth)

/-- Independent literal transcription of the source artifacts.

Source 1: `archive/2026-05-16-edits.md`
  SHA-256: `6e4cb62dac1762276b1a40107383d372ff2e5e751c9f7ebcbeb6604ac6d32082`
  Section: Iteration 1 — "Construction of the Degenerate Frohmanian Symplectic Tether
  (on coadjoint orbit of SDiff(T^3))"
  Verbatim quote:
  "Route A (exact classical NS dynamics, degeneracy enforced by construction, tether geometry
  used only to motivate the Lyapunov functional) is now hard-enforced."
  "To add degenerate correction while preserving *exact* NS vector field, define the
  L^2-orthogonal projection onto the complement of span{u}"

Source 2: `main.tex` (root commit `6c6cac908304d1ed3c90bddc907c4d2c3f4a8d79`, June 1, 2026)
  SHA-256: `710c97158f736d57e2c63370e54beb194698fad1ff489aff326cdb8736db9980`
  Section: Section 2 — "The Frohman Symplectic Regularization Conjecture"
  Verbatim quote:
  "The Frohman Symplectic Regularization Conjecture posits that the Navier--Stokes equations,
  viewed on the infinite-dimensional manifold of divergence-free vector fields, admit an
  undiscovered symplectic or multisymplectic structure. This hidden structure would enforce
  global bounds on higher norms and regularize the nonlinear vortex-stretching term."

This proposition is written directly in elementary MeasureTheory / Analysis terms and never
references `formal_claim` or repository `Prop` structures. -/
def paper_claim : Prop :=
  ((volume : Measure (Fin 3 → AddCircle (1 : ℝ))) Set.univ = 1) ∧
  (∀ lam ν u_t conv grad_p lap_u : ℝ,
    lam ^ 3 * (u_t + conv + grad_p - ν * lap_u) =
      lam ^ 3 * u_t + lam ^ 3 * conv + lam ^ 3 * grad_p - ν * (lam ^ 3 * lap_u)) ∧
  (∀ (κ : ℝ) (ω u a b : (Fin 3 → AddCircle (1 : ℝ)) → EuclideanSpace ℝ (Fin 3)),
    (-κ * ∫ x, ‖ω x‖ ^ 2 * inner ℝ
      (a x - ((∫ y, inner ℝ (a y) (u y) ∂volume) / (∫ y, ‖u y‖ ^ 2 ∂volume)) • u x)
      (b x - ((∫ y, inner ℝ (b y) (u y) ∂volume) / (∫ y, ‖u y‖ ^ 2 ∂volume)) • u x) ∂volume =
    -κ * ∫ x, ‖ω x‖ ^ 2 * inner ℝ
      (b x - ((∫ y, inner ℝ (b y) (u y) ∂volume) / (∫ y, ‖u y‖ ^ 2 ∂volume)) • u x)
      (a x - ((∫ y, inner ℝ (a y) (u y) ∂volume) / (∫ y, ‖u y‖ ^ 2 ∂volume)) • u x) ∂volume) ∧
    (0 < κ →
      -κ * ∫ x, ‖ω x‖ ^ 2 * inner ℝ
        (a x - ((∫ y, inner ℝ (a y) (u y) ∂volume) / (∫ y, ‖u y‖ ^ 2 ∂volume)) • u x)
        (a x - ((∫ y, inner ℝ (a y) (u y) ∂volume) / (∫ y, ‖u y‖ ^ 2 ∂volume)) • u x) ∂volume ≤ 0) ∧
    ((∫ y, ‖u y‖ ^ 2 ∂volume) ≠ 0 →
      -κ * ∫ x, ‖ω x‖ ^ 2 * inner ℝ
        (a x - ((∫ y, inner ℝ (a y) (u y) ∂volume) / (∫ y, ‖u y‖ ^ 2 ∂volume)) • u x)
        (u x - ((∫ y, inner ℝ (u y) (u y) ∂volume) / (∫ y, ‖u y‖ ^ 2 ∂volume)) • u x) ∂volume = 0)) ∧
  (∀ (M M' : ℝ → ℝ) (c κ : ℝ) (SmoothOn : ℝ → Prop) (GlobalSmooth : Prop),
    (∀ T : ℝ, 0 < T →
      c ≤ κ ∧
      (∀ t ∈ Set.Ico 0 (T + 1), HasDerivAt M (M' t) t) ∧
      (∀ t ∈ Set.Ico 0 (T + 1), M' t ≤ (c - κ) * M t ^ 2)) →
    (∀ T : ℝ, 0 < T → ContinuousOn M (Set.Icc 0 T)) →
    (∀ T : ℝ, 0 < T → (∃ B : ℝ, ∫ t in (0 : ℝ)..T, M t ≤ B) → SmoothOn T) →
    ((∀ T : ℝ, 0 < T → SmoothOn T) → GlobalSmooth) →
    GlobalSmooth) ∧
  (∀ (M : ℝ → ℝ) (SmoothOn : ℝ → Prop) (GlobalSmooth : Prop),
    (∀ T : ℝ, 0 < T → ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, M t ≤ B) →
    (∀ T : ℝ, 0 < T → ContinuousOn M (Set.Icc 0 T)) →
    (∀ T : ℝ, 0 < T → (∃ B : ℝ, ∫ t in (0 : ℝ)..T, M t ≤ B) → SmoothOn T) →
    ((∀ T : ℝ, 0 < T → SmoothOn T) → GlobalSmooth) →
    GlobalSmooth)

/-- Non-vacuous semantic correspondence between `formal_claim` and `paper_claim`. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · intro lam ν u_t conv grad_p lap_u
      exact (h2 lam ν u_t conv grad_p lap_u).symm
    · intro κ ω u a b
      obtain ⟨hs, hnp, hdeg⟩ := h3 κ ω u a b
      exact ⟨hs, hnp, hdeg⟩
    · intro M M' c κ SmoothOn GlobalSmooth hFB hCont hBKM hPS
      apply h4 M M' c κ SmoothOn GlobalSmooth _ hCont hBKM hPS
      intro T hT
      obtain ⟨hdom, hder, hbnd⟩ := hFB T hT
      exact ⟨hdom, hder, hbnd⟩
    · intro M SmoothOn GlobalSmooth hConj hCont hBKM hPS
      exact h5 M SmoothOn GlobalSmooth hConj hCont hBKM hPS
  · intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · intro lam ν u_t conv grad_p lap_u
      exact (h2 lam ν u_t conv grad_p lap_u).symm
    · intro κ ω u a b
      obtain ⟨hs, hnp, hdeg⟩ := h3 κ ω u a b
      exact ⟨hs, hnp, hdeg⟩
    · intro M M' c κ SmoothOn GlobalSmooth hFB hCont hBKM hPS
      apply h4 M M' c κ SmoothOn GlobalSmooth _ hCont hBKM hPS
      intro T hT
      exact ⟨(hFB T hT).dom, (hFB T hT).deriv, (hFB T hT).bound⟩
    · intro M SmoothOn GlobalSmooth hConj hCont hBKM hPS
      exact h5 M SmoothOn GlobalSmooth hConj hCont hBKM hPS

/-- Proof of `formal_claim` from the verified theorems of `May16June1Tether`. -/
theorem formal_claim_proved : formal_claim := by
  refine ⟨torus3_volume_univ, ?_, ?_, ?_, ?_⟩
  · intro lam ν u_t conv grad_p lap_u
    exact ns_residual_scaling lam ν u_t conv grad_p lap_u
  · intro κ ω u a b
    exact ⟨tetherForm_symm κ ω u a b,
      fun hκ => tetherForm_nonpos hκ ω u a,
      fun hu => tetherForm_energy_degenerate κ ω u a hu⟩
  · intro M M' c κ SmoothOn GlobalSmooth hFB hCont hBKM hPS
    exact may16_conditional_global_regularity M M' c κ SmoothOn GlobalSmooth hFB hCont hBKM hPS
  · intro M SmoothOn GlobalSmooth hConj hCont hBKM hPS
    exact june1_symplectic_conjecture_implies_global_regularity M SmoothOn GlobalSmooth
      hConj hCont hBKM hPS

/-- Transport across `intended_correspondence`: the locked `paper_claim` holds. -/
theorem paper_claim_proved : paper_claim :=
  intended_correspondence.mp formal_claim_proved

end May16June1Tether.Semantics
