module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The linear form on `E^∨` of a point of the normal cone followed by the map to the total space of
`E` induced by `q : E^∨ ⟶ I/I²` is the linear form on `I/I²` of the point, composed with `q`. -/
theorem normalConeToTotalSpace_linearForm {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (E : FiniteLocallyFreeSheaf U)
    (q : E.dual.obj ⟶ i.conormal.obj) {S : Over U} (p : S ⟶ Over.mk i.normalConeToBase) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv
        ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) S
        (p ≫ normalConeToTotalSpace i E q) =
      (Scheme.Modules.pullback S.hom).map q ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal S
          (p ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) := by
  let q' : (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual ⟶ i.conormal :=
    ObjectProperty.homMk q
  let C := Over.mk i.normalConeToBase
  let ε := (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver
  let σ := (MorphismProperty.Over.forget _ _ U).map
    ((relativeSpec U).map ((symmetricAlgebra U).map q').op)
  have h : normalConeToTotalSpace i E q = ε ≫ σ := by
    refine (Equiv.symm_apply_eq _).2 ?_
    refine Eq.trans ?_ (relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map q' C ε).symm
    refine congrArg ((Scheme.Modules.pullback C.hom).map q ≫ ·) ?_
    refine (congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso C.hom).hom)
      (normalConeCanonicalDegreeOne_app i C (𝟙 C))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans ((Category.comp_id _).trans ?_)
    exact congrArg _ (Category.id_comp ε)
  exact (congrArg _ ((congrArg (p ≫ ·) h).trans (Category.assoc p ε σ).symm)).trans
    (relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map q' S (p ≫ ε))

end HodgeAtoms.Stack
