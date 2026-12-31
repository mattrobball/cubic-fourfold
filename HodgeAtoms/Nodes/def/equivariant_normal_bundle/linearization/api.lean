module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization
import all HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- The chosen linearization acts by the canonical comparison on the dual conormal. -/
theorem equivariantNormalLinearization_pullbackIso {S : Scheme.{0}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Scheme.{0}} {pZ : Z ⟶ S} {pW : W ⟶ S} [IsLocallyNoetherian Z]
    [ModObj G (Over.mk pZ)] [ModObj G (Over.mk pW)] (i : Over.mk pZ ⟶ Over.mk pW)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z ((Scheme.Hom.conormal i.left).obj)) :
    let N := FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩
    (equivariantNormalLinearization (G := G) i hC).pullbackIso =
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ N)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
          (equivariantNormalPullbackIso (G := G) i hC) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ N) := by
  exact (equivariantNormalLinearization_laws (G := G) i hC).choose_spec

end HodgeAtoms
