module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.CoherentLinearizationGeneral

/-- Constructing a coherent linearization retains the given pullback isomorphism. -/
@[blueprint "coherent_linearization_pullback_iso_mk", simp]
theorem pullbackIso_mk
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} {p : X ⟶ S} [ModObj G (Over.mk p)] {E : X.Modules}
    {iso hc hu hm} :
    (CoherentLinearizationGeneral.mk (G := G) (p := p) (E := E) iso hc hu hm).pullbackIso =
      iso :=
  rfl

end HodgeAtoms.CoherentLinearizationGeneral
