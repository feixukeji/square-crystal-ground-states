import SQ
import SQ.A.Unconditional
import SQ.B.Unconditional

/-! Axiom audit: `./build.sh Audit`.  Every line must list only `propext`, `Classical.choice`,
`Quot.sound`, except for the theorems without premises, which also use the axioms of
`native_decide`. -/

-- B: from the certificate
#print axioms SQ.theoremB_of_certificate
#print axioms SQ.theoremBUnequal_of_certificate
#print axioms SQ.theoremB_on_range
#print axioms SQ.mainStatementB_of_certificates
-- A: from the certificates
#print axioms SQ.theoremA_of_certificate
#print axioms SQ.theoremAUnequal_of_certificate
#print axioms SQ.theoremA_on_range
#print axioms SQ.mainStatementA_of_certificates
-- intermediate results
#print axioms SQ.hasEnergy_ewald
#print axioms SQ.staggered_of_contacts
#print axioms SQ.AuxB.theoremB
#print axioms SQ.AuxB.theoremBUnequal
#print axioms SQ.auxB_of_certificate
#print axioms SQ.auxA_of_certificate
#print axioms SQ.HeisRep.completeness
#print axioms SQ.HeisRep.rigidity
#print axioms SQ.Torus.toeplitz
#print axioms SQ.Torus.identity_P
#print axioms SQ.Torus.energy_identity
#print axioms SQ.theoremAUnequal_of_aux
#print axioms SQ.theoremA_of_aux
#print axioms SQ.Blocks.interpolation
#print axioms SQ.Blocks.bijective_of_finite_block
-- no junk values in the statements
#print axioms SQ.summable_selfSum_term
#print axioms SQ.integrable_background

-- Theorem A without premises (the extra axioms are those of `native_decide`)
#print axioms SQ.theoremA_half_four_fifths
#print axioms SQ.mainStatementA
#print axioms SQ.exists_squarePair
#print axioms SQ.eSqA_is_attained
#print SQ.MainStatementA

-- Theorem B without premises
#print axioms SQ.certificateB_range
#print axioms SQ.mainStatementB
#print SQ.MainStatementB

-- the statements
#print SQ.TheoremB
#print SQ.TheoremBUnequal
#print SQ.TheoremA
#print SQ.TheoremAUnequal
