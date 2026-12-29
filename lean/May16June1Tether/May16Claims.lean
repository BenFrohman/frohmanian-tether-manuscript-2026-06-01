/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import May16June1Tether.Torus3

/-!
# lean.May16June1Tether.May16Claims

Faithful Lean 4 formalization of the claims in:
1. The May 16, 2026 Frohmanian Symplectic Tether editing log (`archive/2026-05-16-edits.md`,
   SHA-256 `6e4cb62dac1762276b1a40107383d372ff2e5e751c9f7ebcbeb6604ac6d32082`).
2. The June 1, 2026 manuscript (`main.tex`, root commit `6c6cac908304d1ed3c90bddc907c4d2c3f4a8d79`).

Every unproved analytical hypothesis (Form B, Lyapunov inequality, Beale–Kato–Majda criterion,
parabolic smoothing, and the June 1 symplectic and holographic conjectures) is represented as
its own named `Prop` taken as an explicit argument. Nothing here claims that the 3D
Navier–Stokes Millennium Problem is solved.
-/

namespace May16June1Tether

open Set

/-! ## 1. Exact 3D Navier–Stokes Scaling Symmetry and Energy Supercriticality -/

/-- Exact Navier–Stokes scaling transformation `u_λ(x, t) = λ u(λ x, λ² t)`. -/
def nsScale (lam : ℝ) (u : (Fin 3 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : Fin 3 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  lam • u (lam • x) (lam ^ 2 * t)

/-- The Navier–Stokes residual scales homogeneously by `λ³` under `u_λ(x,t) = λ u(λ x, λ² t)`,
`p_λ(x,t) = λ² p(λ x, λ² t)` with viscosity `ν` held fixed (viscosity is marginal). -/
theorem ns_residual_scaling (lam ν u_t conv grad_p lap_u : ℝ) :
    (lam ^ 3 * u_t) + (lam ^ 3 * conv) + (lam ^ 3 * grad_p) - ν * (lam ^ 3 * lap_u) =
      lam ^ 3 * (u_t + conv + grad_p - ν * lap_u) := by
  ring

/-- In 3D, kinetic energy `E(u) = ½ ∫ |u|² dx` is supercritical: under `u_λ(x,t) = λ u(λ x, λ² t)`,
`|u_λ|² dx = λ² · λ⁻³ |u|² dy = λ⁻¹ |u|² dy`. -/
theorem ns_energy_supercritical_3d {lam E : ℝ} (hlam : lam ≠ 0) :
    lam ^ 2 * lam⁻¹ ^ 3 * E = lam⁻¹ * E := by
  field_simp [hlam]

/-! ## 2. Route A Degeneracy and Symplectic Obstruction on 𝕋³ -/

/-- Route A degeneracy on `𝕋³`: adding the `Π_u`-projected tether `B_ω(dF, u)` leaves the
classical rate unchanged whenever `‖u‖²_{L²} ≠ 0`. -/
theorem routeA_zero_damping_on_energy (κ classicalRate : ℝ) (ω u dF : VecField)
    (hu : l2NormSq u ≠ 0) :
    classicalRate + tetherForm κ ω u dF u = classicalRate := by
  rw [tetherForm_energy_degenerate κ ω u dF hu, add_zero]

/-- Any bilinear form that is both symmetric and antisymmetric vanishes identically. -/
theorem symm_and_antisymm_implies_zero {V : Type*} (B : V → V → ℝ)
    (hs : ∀ a b, B a b = B b a) (ha : ∀ a b, B a b = -B b a) (a b : V) :
    B a b = 0 := by
  have h1 := hs a b
  have h2 := ha a b
  linarith

/-- Honest obstruction: a nontrivial tether form (`B_ω(v, v) < 0`) is not antisymmetric,
hence is not a symplectic 2-form. -/
theorem nontrivial_tetherForm_not_antisymm {κ : ℝ} {ω u v : VecField}
    (hneg : tetherForm κ ω u v v < 0) :
    ¬ (∀ a b, tetherForm κ ω u a b = -tetherForm κ ω u b a) := by
  intro ha
  have h0 := symm_and_antisymm_implies_zero (tetherForm κ ω u) (tetherForm_symm κ ω u) ha v v
  linarith

/-- Honest scaling obstruction (May 16 log Iteration 2): `M⁸` scales as `λ¹⁶` while `b` scales
as `λ⁵`, so no uniform constant `C` bounds `M⁸ ≤ C b` across all rescalings `λ > 0`. -/
theorem m8_not_uniformly_bounded_by_b {M₀ b₀ : ℝ} (hM : 0 < M₀) (hb : 0 < b₀) (C : ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ C * (lam ^ 5 * b₀) < (lam ^ 2 * M₀) ^ 8 := by
  have hM8 : 0 < M₀ ^ 8 := pow_pos hM 8
  refine ⟨max 1 (|C| * b₀ / M₀ ^ 8 + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  set lam := max 1 (|C| * b₀ / M₀ ^ 8 + 1)
  have h1 : 1 ≤ lam := le_max_left _ _
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one h1
  have h2 : |C| * b₀ / M₀ ^ 8 + 1 ≤ lam := le_max_right _ _
  have h3 : |C| * b₀ < lam * M₀ ^ 8 := by
    have hmul : (|C| * b₀ / M₀ ^ 8 + 1) * M₀ ^ 8 ≤ lam * M₀ ^ 8 :=
      mul_le_mul_of_nonneg_right h2 hM8.le
    have hdiv : (|C| * b₀ / M₀ ^ 8) * M₀ ^ 8 = |C| * b₀ := div_mul_cancel₀ _ hM8.ne'
    nlinarith
  have hpow : lam ^ 6 ≤ lam ^ 16 := by
    have : lam ^ 6 * 1 ≤ lam ^ 6 * lam ^ 10 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (pow_nonneg hlam.le 6)
    simpa [← pow_add] using this
  have hCb : C * b₀ ≤ |C| * b₀ := mul_le_mul_of_nonneg_right (le_abs_self C) hb.le
  have hstep1 : C * (lam ^ 5 * b₀) ≤ (|C| * b₀) * lam ^ 5 := by
    have := mul_le_mul_of_nonneg_right hCb (pow_nonneg hlam.le 5)
    linarith
  have hstep2 : (|C| * b₀) * lam ^ 5 < (lam * M₀ ^ 8) * lam ^ 5 :=
    mul_lt_mul_of_pos_right h3 (pow_pos hlam 5)
  have hstep3 : (lam * M₀ ^ 8) * lam ^ 5 = lam ^ 6 * M₀ ^ 8 := by ring
  have hstep4 : lam ^ 6 * M₀ ^ 8 ≤ lam ^ 16 * M₀ ^ 8 :=
    mul_le_mul_of_nonneg_right hpow hM8.le
  have hstep5 : (lam ^ 2 * M₀) ^ 8 = lam ^ 16 * M₀ ^ 8 := by ring
  linarith

/-! ## 3. Named Hypotheses for Conditional Regularity (May 16 Log & June 1 Manuscript) -/

/-- Named hypothesis (Form B): the sup-vorticity `M` satisfies `M'(t) ≤ (c - κ) M(t)²`
on `[0, T)` with `c ≤ κ`. Never derived from Navier–Stokes here. -/
structure FormBHypothesis (M M' : ℝ → ℝ) (T c κ : ℝ) : Prop where
  dom : c ≤ κ
  deriv : ∀ t ∈ Set.Ico 0 T, HasDerivAt M (M' t) t
  bound : ∀ t ∈ Set.Ico 0 T, M' t ≤ (c - κ) * M t ^ 2

/-- Named hypothesis (May 16 log Lyapunov inequality): `S'(t) ≤ C - κ'' b(t)` with `κ > 0`,
`κ'' ≥ 0`, `b ≥ 0`, and `(κ/4) b ≤ S` on `[0, T)`. -/
structure LyapunovInequalityHypothesis (S S' b : ℝ → ℝ) (T C κ κ'' : ℝ) : Prop where
  hκ : 0 < κ
  hκ'' : 0 ≤ κ''
  hb : ∀ t ∈ Set.Ico 0 T, 0 ≤ b t
  hSb : ∀ t ∈ Set.Ico 0 T, κ / 4 * b t ≤ S t
  deriv : ∀ t ∈ Set.Ico 0 T, HasDerivAt S (S' t) t
  ineq : ∀ t ∈ Set.Ico 0 T, S' t ≤ C - κ'' * b t

/-- Named hypothesis (Beale–Kato–Majda continuation criterion): finiteness of `∫₀ᵀ M(s) ds`
implies smoothness on `[0, T]`. -/
def BKMCriterion (M : ℝ → ℝ) (SmoothOn : ℝ → Prop) : Prop :=
  ∀ T : ℝ, 0 < T → (∃ B : ℝ, ∫ t in (0 : ℝ)..T, M t ≤ B) → SmoothOn T

/-- Named hypothesis (parabolic smoothing): smoothness on every finite interval `[0, T]`
implies global smoothness. -/
def ParabolicSmoothing (SmoothOn : ℝ → Prop) (GlobalSmooth : Prop) : Prop :=
  (∀ T : ℝ, 0 < T → SmoothOn T) → GlobalSmooth

/-- Named hypothesis (June 1 manuscript, Section 2 — Frohman Symplectic Regularization
Conjecture): a hidden symplectic/multisymplectic structure enforces a uniform bound on the
vorticity norm `M(t)` on every finite interval `[0, T]`. -/
def June1SymplecticConjectureHypothesis (M : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, M t ≤ B

/-- Named hypothesis (June 1 manuscript, Section 3 — Frohman Holographic Dual Regularization
Conjecture): bulk horizon regularity enforces a global bound on thermal/viscous dissipation
signatures with no runaway hotspots. -/
def June1HolographicConjectureHypothesis (DissipationMax : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → DissipationMax t ≤ B

/-! ## 4. Proved Conditional Theorems -/

/-- Under `FormBHypothesis`, `M(t) ≤ M(0)` for all `t ∈ [0, T)`. -/
theorem formB_ceiling (M M' : ℝ → ℝ) (T c κ : ℝ) (h : FormBHypothesis M M' T c κ) :
    ∀ t ∈ Set.Ico 0 T, M t ≤ M 0 := by
  intro t ht
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have anti : AntitoneOn M (Set.Ico 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) (f' := M')
    · exact fun s hs => (h.deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (h.deriv s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have h1 := h.bound s (interior_subset hs)
      have h2 : (c - κ) * M s ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.dom) (sq_nonneg _)
      linarith
  exact anti ⟨le_refl 0, hT⟩ ht ht.1

/-- Under `LyapunovInequalityHypothesis`, `b(t) ≤ 4 (S(0) + C t) / κ` for all `t ∈ [0, T)`. -/
theorem lyapunov_b_bound (S S' b : ℝ → ℝ) (T C κ κ'' : ℝ)
    (h : LyapunovInequalityHypothesis S S' b T C κ κ'') :
    ∀ t ∈ Set.Ico 0 T, b t ≤ 4 * (S 0 + C * t) / κ := by
  intro t ht
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  let g : ℝ → ℝ := fun s => S s - C * s
  let g' : ℝ → ℝ := fun s => S' s - C
  have hg_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivAt g (g' s) s := by
    intro s hs
    have h1 := h.deriv s hs
    have h2 : HasDerivAt (fun x => C * x) C s := by
      simpa using (hasDerivAt_id s).const_mul C
    exact h1.sub h2
  have anti : AntitoneOn g (Set.Ico 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) (f' := g')
    · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg_deriv s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have hsI := interior_subset hs
      have h1 := h.ineq s hsI
      have h2 : 0 ≤ κ'' * b s := mul_nonneg h.hκ'' (h.hb s hsI)
      change S' s - C ≤ 0
      linarith
  have hgt : g t ≤ g 0 := anti ⟨le_refl 0, hT⟩ ht ht.1
  have hSt : S t ≤ S 0 + C * t := by
    change S t - C * t ≤ S 0 - C * 0 at hgt
    linarith
  have hSb := h.hSb t ht
  have hκ := h.hκ
  rw [le_div_iff₀ hκ]
  linarith

/-- Conditional global regularity from the May 16 log's Form B hypothesis + BKM + parabolic
smoothing. Every analytical hypothesis is explicit. -/
theorem may16_conditional_global_regularity
    (M M' : ℝ → ℝ) (c κ : ℝ) (SmoothOn : ℝ → Prop) (GlobalSmooth : Prop)
    (hFormB : ∀ T : ℝ, 0 < T → FormBHypothesis M M' (T + 1) c κ)
    (hCont : ∀ T : ℝ, 0 < T → ContinuousOn M (Set.Icc 0 T))
    (hBKM : BKMCriterion M SmoothOn)
    (hPS : ParabolicSmoothing SmoothOn GlobalSmooth) :
    GlobalSmooth := by
  apply hPS
  intro T hT
  apply hBKM T hT
  refine ⟨M 0 * T, ?_⟩
  have hceil : ∀ t ∈ Set.Icc 0 T, M t ≤ M 0 := by
    intro t ht
    exact formB_ceiling M M' (T + 1) c κ (hFormB T hT) t ⟨ht.1, by linarith [ht.2]⟩
  have hintM : IntervalIntegrable M MeasureTheory.volume 0 T :=
    (hCont T hT).intervalIntegrable_of_Icc hT.le
  have hintC : IntervalIntegrable (fun _ : ℝ => M 0) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  calc
    ∫ t in (0 : ℝ)..T, M t
        ≤ ∫ _ in (0 : ℝ)..T, M 0 :=
          intervalIntegral.integral_mono_on hT.le hintM hintC hceil
    _ = M 0 * T := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Conditional global regularity from the June 1 manuscript's Symplectic Regularization
Conjecture hypothesis + BKM + parabolic smoothing. -/
theorem june1_symplectic_conjecture_implies_global_regularity
    (M : ℝ → ℝ) (SmoothOn : ℝ → Prop) (GlobalSmooth : Prop)
    (hConj : June1SymplecticConjectureHypothesis M)
    (hCont : ∀ T : ℝ, 0 < T → ContinuousOn M (Set.Icc 0 T))
    (hBKM : BKMCriterion M SmoothOn)
    (hPS : ParabolicSmoothing SmoothOn GlobalSmooth) :
    GlobalSmooth := by
  apply hPS
  intro T hT
  obtain ⟨B, hB⟩ := hConj T hT
  apply hBKM T hT
  refine ⟨B * T, ?_⟩
  have hintM : IntervalIntegrable M MeasureTheory.volume 0 T :=
    (hCont T hT).intervalIntegrable_of_Icc hT.le
  have hintB : IntervalIntegrable (fun _ : ℝ => B) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  calc
    ∫ t in (0 : ℝ)..T, M t
        ≤ ∫ _ in (0 : ℝ)..T, B :=
          intervalIntegral.integral_mono_on hT.le hintM hintB hB
    _ = B * T := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

end May16June1Tether
