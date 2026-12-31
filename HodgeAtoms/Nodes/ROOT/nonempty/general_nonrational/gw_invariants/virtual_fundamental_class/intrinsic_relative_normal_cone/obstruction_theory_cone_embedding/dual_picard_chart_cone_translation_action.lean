module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_action
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- For a map `d : F₀ ⟶ F₁` of finite locally free sheaves on a scheme `U`, the additive group
of the total space of `F₀` acts on the graded cone scheme of the symmetric cone algebra of the
dual of `F₁` by translation through `d`, transported along the identification of that cone with
the total space of `F₁`. -/
@[instance_reducible]
noncomputable def dualPicardChartTranslationConeAddModObj {U : Scheme.{u}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual).obj) :
    let G := (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F₀)
    letI : AddGrpObj G := addGrpObjTotalSpaceScheme F₀
    AddModObj G (Over.mk (gradedConeProj
        (dualPicardChartSymmetricConeAlgebra
          ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual) hD))) := by
  let B := dualPicardChartSymmetricConeAlgebra
    ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual) hD
  let G := ((totalSpaceAddGrp U).obj F₀).X
  let V := ((totalSpaceAddGrp U).obj F₁).X
  let W : Over U := (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F₁)
  letI : AddGrpObj G := addGrpObjTotalSpaceScheme F₀
  letI : AddGrpObj V := addGrpObjTotalSpaceScheme F₁
  letI : IsAddMonHom ((totalSpaceAddGrp U).map d).hom.hom :=
    isAddMonHom_totalSpaceScheme_map d
  letI : AddModObj V V := AddModObj.regular V
  letI : AddModObj G V :=
    AddMod.scalarRestriction ((totalSpaceAddGrp U).map d).hom.hom V
  letI : IsAddMonHom (Iso.refl G).hom := inferInstanceAs (IsAddMonHom (𝟙 G))
  letI : AddModObj G W :=
    AddModObj.ofIso (Iso.refl G)
      (eqToIso (totalSpaceAddGrp_obj_X (X := U) (E := F₁)))
  exact AddModObj.ofIso (Iso.refl G)
    (dualPicardChartConeSchemeTotalSpaceOverIso F₁ hD).symm

end HodgeAtoms
