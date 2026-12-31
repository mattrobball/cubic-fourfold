module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_counit_linearity

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and a sheaf of f⁻¹R-modules M, the f⁻¹R-module sheaf morphism from the inverse image of the direct image of M to M induced sectionwise by the geometric adjunction counit. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_counit_app"]
noncomputable def moduleInverseImageDirectImageCounitApp
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage φ.geometric).obj R))) :
    (moduleInverseImage φ.geometric R).obj
      ((moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).obj M) ⟶ M where
  val :=
    let Y := (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let L := (moduleInverseImage φ.geometric R).obj
      ((moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).obj M)
    { app V := ModuleCat.ofHom (X := L.val.obj V) (Y := M.val.obj V)
        { toFun := (φ.geometric.adj.counit.app Y).hom.app V
          map_add' := (moduleInverseImageDirectImageCounitLinearity φ M V).1
          map_smul' := (moduleInverseImageDirectImageCounitLinearity φ M V).2 }
      naturality := fun {V W} g => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          ((φ.geometric.adj.counit.app Y).hom.naturality g) x }

end CategoryTheory.Sheaf
