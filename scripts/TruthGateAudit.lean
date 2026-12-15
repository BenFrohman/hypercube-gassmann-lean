/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import HypercubeGassmann.Semantics

/-!
# Truth Gate axiom audit

Run by `scripts/verify-lock.sh` with `lake env lean scripts/TruthGateAudit.lean`. Every locked
public theorem and every intended correspondence must depend only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms HypercubeGassmann.Semantics.paper_claim_prop_2_2_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_prop_dihedral_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_sec_2_1_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_torus_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_lem_splice_sign_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_ham_iff_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_parity_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_five_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_tab_splices_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_general_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_tab_general_holds
#print axioms HypercubeGassmann.Semantics.intended_correspondence_prop_2_2
#print axioms HypercubeGassmann.Semantics.intended_correspondence_prop_dihedral
#print axioms HypercubeGassmann.Semantics.intended_correspondence_sec_2_1
#print axioms HypercubeGassmann.Semantics.intended_correspondence_thm_torus
#print axioms HypercubeGassmann.Semantics.intended_correspondence_lem_splice_sign
#print axioms HypercubeGassmann.Semantics.intended_correspondence_thm_ham_iff
#print axioms HypercubeGassmann.Semantics.intended_correspondence_thm_parity
#print axioms HypercubeGassmann.Semantics.intended_correspondence_thm_five
#print axioms HypercubeGassmann.Semantics.intended_correspondence_tab_splices
#print axioms HypercubeGassmann.Semantics.intended_correspondence_thm_general
#print axioms HypercubeGassmann.Semantics.intended_correspondence_tab_general
