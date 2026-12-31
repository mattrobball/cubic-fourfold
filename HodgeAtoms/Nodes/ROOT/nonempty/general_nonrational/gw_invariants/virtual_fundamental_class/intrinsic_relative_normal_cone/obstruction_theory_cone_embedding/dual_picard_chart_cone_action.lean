module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_local_cone
import Mathlib.CategoryTheory.Monoidal.Mod

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- The isomorphism in `Over U` between `Over.mk (gradedConeProj B)` of the symmetric cone
algebra of the dual of a finite locally free sheaf `F` and the total space of `F` seen as an
object of `Over U`, from the cone-scheme/total-space isomorphism. -/
noncomputable def dualPicardChartConeSchemeTotalSpaceOverIso {U : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf U)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual).obj) :
    Over.mk (gradedConeProj
        (dualPicardChartSymmetricConeAlgebra
          ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual) hD)) ≅
      (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F) :=
  Over.isoMk (dualPicardChartConeSchemeIsoTotalSpace F hD)
    (dualPicardChartConeSchemeIsoTotalSpace_hom_proj F hD)

/-- The additive group object on the total space of a finite locally free sheaf `F` acts on the
graded cone scheme of the symmetric cone algebra of the dual of `F` by translation, transported
along the isomorphism between the cone scheme and the total space. -/
@[instance_reducible]
noncomputable def dualPicardChartConeSchemeAddModObj {U : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf U)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual).obj) :
    let G := (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F)
    letI : AddGrpObj G := addGrpObjTotalSpaceScheme F
    AddModObj G (Over.mk (gradedConeProj
        (dualPicardChartSymmetricConeAlgebra
          ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual) hD))) := by
  let B := dualPicardChartSymmetricConeAlgebra
    ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F.dual) hD
  let G := (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F)
  letI : AddGrpObj G := addGrpObjTotalSpaceScheme F
  letI : AddModObj G G := AddModObj.regular G
  letI : IsAddMonHom (Iso.refl G).hom := inferInstanceAs (IsAddMonHom (𝟙 G))
  exact AddModObj.ofIso (Iso.refl G)
    (dualPicardChartConeSchemeTotalSpaceOverIso F hD).symm

end HodgeAtoms
