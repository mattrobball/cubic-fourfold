module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_unit_app

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the geometric module unit components moduleInverseImageDirectImageUnitApp φ are natural with respect to morphisms of sheaves of R-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_unit_naturality"]
theorem moduleInverseImageDirectImageUnitNaturality
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    {M N : SheafOfModules.{w} (ringCatSheaf R)} (f : M ⟶ N) :
    f ≫ moduleInverseImageDirectImageUnitApp φ N =
      moduleInverseImageDirectImageUnitApp φ M ≫
        (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).map
          ((moduleInverseImage φ.geometric R).map f) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  change (φ.geometric.adj.unit.app (U.obj N)).hom.app V ((U.map f).hom.app V x) =
    (φ.geometric.R.map (φ.geometric.L.map (U.map f))).hom.app V
      ((φ.geometric.adj.unit.app (U.obj M)).hom.app V x)
  exact congr_fun (congr_arg (fun t => t.hom.app V)
    (φ.geometric.adj.unit.naturality (U.map f))) x

end CategoryTheory.Sheaf
