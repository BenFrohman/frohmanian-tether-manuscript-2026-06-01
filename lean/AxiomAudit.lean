/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import MirrorMetriplectic.Basic
import MirrorMetriplectic.PaperResults
import May16June1Tether.Torus3
import May16June1Tether.May16Claims
import May16June1Tether.Semantics

/-!
# lean.AxiomAudit

Machine-checked Lean 4 module.
-/

set_option pp.width 200

open MirrorMetriplectic
#print axioms energy_conserved
#print axioms entropy_monotone
#print axioms mirror_symm
#print axioms mirror_not_two_form
#print axioms antisymm_iff_symPart_zero
#print axioms proj_degenerate
#print axioms tether_symm
#print axioms tether_psd
#print axioms tether_proj_degenerate
#print axioms riccati_bound
#print axioms tetherTensor_symm_psd
#print axioms sub_symm_antisymm_iff
#print axioms tetherMetric_degenerate
#print axioms metriplectic_rates
#print axioms mirror_principle
#print axioms riccati_bound_Icc
#print axioms conditional_regularity

open May16June1Tether
#print axioms torus3_volume_univ
#print axioms l2Inner_ae_congr
#print axioms piU_self_ae_eq_zero
#print axioms tetherForm_symm
#print axioms tetherForm_nonpos
#print axioms tetherForm_ae_congr
#print axioms tetherForm_energy_degenerate
#print axioms tetherForm_strictly_neg_of_ae_pos
#print axioms scale_unique_of_nontrivial
#print axioms ns_residual_scaling
#print axioms ns_energy_supercritical_3d
#print axioms routeA_zero_damping_on_energy
#print axioms symm_and_antisymm_implies_zero
#print axioms nontrivial_tetherForm_not_antisymm
#print axioms m8_not_uniformly_bounded_by_b
#print axioms formB_ceiling
#print axioms lyapunov_b_bound
#print axioms may16_conditional_global_regularity
#print axioms june1_symplectic_conjecture_implies_global_regularity
#print axioms May16June1Tether.Semantics.intended_correspondence
#print axioms May16June1Tether.Semantics.formal_claim_proved
#print axioms May16June1Tether.Semantics.paper_claim_proved
