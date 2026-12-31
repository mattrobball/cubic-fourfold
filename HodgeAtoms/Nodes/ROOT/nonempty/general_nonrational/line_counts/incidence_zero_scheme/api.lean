module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles
import TauCeti.AlgebraicGeometry.Chow.Pushforward

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- Compute the incidence degree on its cycle representative, before taking the quotient. -/
@[blueprint "HodgeAtoms.incidenceZeroLength_eq_degree"]
theorem incidenceZeroLength_eq_degree (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
    letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
    haveI : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
    haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
    haveI : CompactSpace W := (quasiCompact_iff_compactSpace (W ↘ Spec (.of ℂ))).mp inferInstance
    incidenceZeroLength a b F hF M N =
      AlgebraicCycle.degree (W ↘ Spec (.of ℂ))
        (Chow.closedSubschemeCycle (incidenceZeroIdeal a b F hF M N).subschemeι 0).val := by
  intro W
  letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  haveI : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
  haveI : CompactSpace W := (quasiCompact_iff_compactSpace (W ↘ Spec (.of ℂ))).mp inferInstance
  let α := Chow.closedSubschemeCycle (incidenceZeroIdeal a b F hF M N).subschemeι 0
  exact (Chow.properDegreeOfZeroCycles_cycleClass ℂ W α).trans (cyclesDegree_eq_degree ℂ α)

end HodgeAtoms
