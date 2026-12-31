module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- The linearization of the normal bundle `N = C^∨` of an equivariant closed immersion `Z ⟶ W`
with finite locally free conormal sheaf `C`, for a flat group scheme, induced by the action on
`W`: its isomorphism `a^* N ≅ q^* N` is `equivariantNormalPullbackIso`. -/
@[blueprint "equivariant_normal_linearization"]
noncomputable def equivariantNormalLinearization {S : Scheme.{0}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Scheme.{0}} {pZ : Z ⟶ S} {pW : W ⟶ S} [IsLocallyNoetherian Z]
    [ModObj G (Over.mk pZ)] [ModObj G (Over.mk pW)] (i : Over.mk pZ ⟶ Over.mk pW)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z ((Scheme.Hom.conormal i.left).obj)) :
    CoherentLinearizationGeneral (G := G) pZ
      (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).obj :=
  (equivariantNormalLinearization_laws (G := G) i hC).choose

end HodgeAtoms
