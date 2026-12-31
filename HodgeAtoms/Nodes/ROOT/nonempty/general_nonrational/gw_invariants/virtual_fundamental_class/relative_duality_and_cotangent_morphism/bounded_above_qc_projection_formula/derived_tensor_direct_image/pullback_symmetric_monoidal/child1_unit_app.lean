module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_unit_linearity

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and a sheaf of R-modules M, the R-module sheaf morphism from M to the direct image of its inverse image induced sectionwise by the geometric adjunction unit. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_unit_app"]
noncomputable def moduleInverseImageDirectImageUnitApp
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    M ⟶ (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).obj
      ((moduleInverseImage φ.geometric R).obj M) where
  val :=
    let X := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let N := (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).obj
      ((moduleInverseImage φ.geometric R).obj M)
    { app V := ModuleCat.ofHom (X := M.val.obj V) (Y := N.val.obj V)
        { toFun := (φ.geometric.adj.unit.app X).hom.app V
          map_add' := (moduleInverseImageDirectImageUnitLinearity φ M V).1
          map_smul' := (moduleInverseImageDirectImageUnitLinearity φ M V).2 }
      naturality := fun {V W} g => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          ((φ.geometric.adj.unit.app X).hom.naturality g) x }

end CategoryTheory.Sheaf
