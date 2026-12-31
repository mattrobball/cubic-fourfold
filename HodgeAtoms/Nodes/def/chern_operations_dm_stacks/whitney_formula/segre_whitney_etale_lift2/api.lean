module

public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift2
import all HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift2
import StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.TargetChange

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section CarrierToEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)

/-- The section-pair morphism at the top open sends the identity point to the
restriction of `j.2` along `⊤.ι`. -/
theorem etaleElem_topSectionPair_map_val
    (V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) (j : V.V.obj.Elements) :
    V.V.obj.map (⊤ : (etaleElemToCoGroth V j).base.Opens).ι.op j.2 =
      ((etaleElem_topSectionPair Y hY V j).1.hom.app
        (op (⊤ : (etaleElemToCoGroth V j).base.Opens).toScheme))
        (𝟙 (⊤ : (etaleElemToCoGroth V j).base.Opens).toScheme) := by
  have h1 : (etaleElem_topSectionPair Y hY V j).1.hom =
      yoneda.map (⊤ : (etaleElemToCoGroth V j).base.Opens).ι ≫ yonedaEquiv.symm j.2 := rfl
  rw [h1]
  show V.V.obj.map (⊤ : (etaleElemToCoGroth V j).base.Opens).ι.op j.2 =
    (yonedaEquiv.symm j.2).app (op (⊤ : (etaleElemToCoGroth V j).base.Opens).toScheme)
      (⊤ : (etaleElemToCoGroth V j).base.Opens).ι
  exact (yonedaEquiv_symm_app_apply j.2 _ _).symm

/-- Restricting the section-pair value at the top open back along `ι⁻¹` recovers `j.2`. -/
theorem etaleElem_topSectionPair_map_val_inv
    (V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) (j : V.V.obj.Elements)
    [IsIso (⊤ : (etaleElemToCoGroth V j).base.Opens).ι] :
    V.V.obj.map (inv (⊤ : (etaleElemToCoGroth V j).base.Opens).ι).op
        ((etaleElem_topSectionPair Y hY V j).1.hom.app
          (op (⊤ : (etaleElemToCoGroth V j).base.Opens).toScheme)
          (𝟙 (⊤ : (etaleElemToCoGroth V j).base.Opens).toScheme)) = j.2 := by
  have h1 : (etaleElem_topSectionPair Y hY V j).1.hom =
      yoneda.map (⊤ : (etaleElemToCoGroth V j).base.Opens).ι ≫ yonedaEquiv.symm j.2 := rfl
  rw [h1]
  show V.V.obj.map (inv (⊤ : (etaleElemToCoGroth V j).base.Opens).ι).op
      ((yonedaEquiv.symm j.2).app (op (⊤ : (etaleElemToCoGroth V j).base.Opens).toScheme)
        (⊤ : (etaleElemToCoGroth V j).base.Opens).ι) = j.2
  have hnat : (yonedaEquiv.symm j.2).app (op (etaleElemToCoGroth V j).base)
        ((yoneda.obj (etaleElemToCoGroth V j).base).map
          (inv (⊤ : (etaleElemToCoGroth V j).base.Opens).ι).op
          (⊤ : (etaleElemToCoGroth V j).base.Opens).ι) =
      V.V.obj.map (inv (⊤ : (etaleElemToCoGroth V j).base.Opens).ι).op
        ((yonedaEquiv.symm j.2).app (op (⊤ : (etaleElemToCoGroth V j).base.Opens).toScheme)
          (⊤ : (etaleElemToCoGroth V j).base.Opens).ι) :=
    CategoryTheory.ConcreteCategory.congr_hom
      ((yonedaEquiv.symm j.2).naturality (inv (⊤ : (etaleElemToCoGroth V j).base.Opens).ι).op)
      (⊤ : (etaleElemToCoGroth V j).base.Opens).ι
  have hmap : (yoneda.obj (etaleElemToCoGroth V j).base).map
        (inv (⊤ : (etaleElemToCoGroth V j).base.Opens).ι).op
        (⊤ : (etaleElemToCoGroth V j).base.Opens).ι =
      𝟙 (etaleElemToCoGroth V j).base := by
    show inv (⊤ : (etaleElemToCoGroth V j).base.Opens).ι ≫
        (⊤ : (etaleElemToCoGroth V j).base.Opens).ι = _
    exact IsIso.inv_hom_id _
  have h2 : (yonedaEquiv.symm j.2).app (op (etaleElemToCoGroth V j).base)
        (𝟙 (etaleElemToCoGroth V j).base) = j.2 :=
    (yonedaEquiv_symm_app_apply j.2 _ _).trans
      (CategoryTheory.ConcreteCategory.congr_hom
        (CategoryTheory.Functor.map_id V.V.obj (op (etaleElemToCoGroth V j).base)) j.2)
  exact hnat.symm.trans ((congrArg ((yonedaEquiv.symm j.2).app _) hmap).trans h2)

end CarrierToEtale

end HodgeAtoms.Stack
