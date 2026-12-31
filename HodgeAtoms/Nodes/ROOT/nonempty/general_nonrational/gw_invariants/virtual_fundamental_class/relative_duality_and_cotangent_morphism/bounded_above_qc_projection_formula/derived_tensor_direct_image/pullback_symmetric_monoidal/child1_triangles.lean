module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_counit

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the geometric module unit moduleInverseImageDirectImageUnit φ and counit moduleInverseImageDirectImageCounit φ satisfy the left and right adjunction triangle identities. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_triangles"]
theorem moduleInverseImageDirectImageTriangles
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    let L := moduleInverseImage φ.geometric R
    let R' := moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }
    (Functor.whiskerRight (moduleInverseImageDirectImageUnit φ) L ≫
      (Functor.associator L R' L).hom ≫
      Functor.whiskerLeft L (moduleInverseImageDirectImageCounit φ) =
      𝟙 (𝟭 _ ⋙ L)) ∧
    (Functor.whiskerLeft R' (moduleInverseImageDirectImageUnit φ) ≫
      (Functor.associator R' L R').inv ≫
      Functor.whiskerRight (moduleInverseImageDirectImageCounit φ) R' =
      𝟙 (R' ⋙ 𝟭 _)) := by
  constructor
  · ext M V x
    simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
      NatTrans.comp_app, NatTrans.id_app, Category.id_comp,
      SheafOfModules.comp_val, SheafOfModules.id_val,
      PresheafOfModules.comp_app, PresheafOfModules.id_app,
      ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
    let f := φ.geometric
    let X := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    change (f.adj.counit.app (f.L.obj X)).hom.app V
      ((f.L.map (f.adj.unit.app X)).hom.app V x) = x
    exact congr_fun (congr_arg (fun t => t.hom.app V)
      (f.adj.left_triangle_components X)) x
  · ext M V x
    simp only [Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
      NatTrans.comp_app, NatTrans.id_app, Category.id_comp,
      SheafOfModules.comp_val, SheafOfModules.id_val,
      PresheafOfModules.comp_app, PresheafOfModules.id_app,
      ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
    let f := φ.geometric
    let Y := (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    change (f.R.map (f.adj.counit.app Y)).hom.app V
      ((f.adj.unit.app (f.R.obj Y)).hom.app V x) = x
    exact congr_fun (congr_arg (fun t => t.hom.app V)
      (f.adj.right_triangle_components Y)) x

end CategoryTheory.Sheaf
