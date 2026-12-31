module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import all TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open ProjectiveBundles.projectiveBundle

namespace HodgeAtoms

/-- The hom of `relativeProjPullbackIso` is the relative `Proj` morphism induced by
`pullbackGradedSymmetricAlgebraIso`. -/
theorem relativeProjPullbackIso_hom {X Y : Scheme} (c : X ⟶ Y)
    (F : QuasicoherentSheaf Y) :
    (relativeProjPullbackIso c F).hom =
      CommMon.relativeProjMap
        ((show ((GradedQuasicoherentAlgebra.pullback c).obj
              ((gradedSymmetricAlgebra Y).obj F)).obj ≅
            ((gradedSymmetricAlgebra X).obj
              ((QuasicoherentSheaf.pullback c).obj F)).obj
          from (ObjectProperty.ι _).mapIso
            (pullbackGradedSymmetricAlgebraIso c F)).hom)
        (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) :=
  CommMon.relativeProjMapIso_hom _

end HodgeAtoms
