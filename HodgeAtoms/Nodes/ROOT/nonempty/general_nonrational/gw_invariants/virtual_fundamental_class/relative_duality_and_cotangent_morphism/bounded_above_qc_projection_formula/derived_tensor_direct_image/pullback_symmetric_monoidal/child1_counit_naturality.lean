module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_counit_app

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the geometric module counit components moduleInverseImageDirectImageCounitApp φ are natural with respect to morphisms of sheaves of f⁻¹R-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_counit_naturality"]
theorem moduleInverseImageDirectImageCounitNaturality
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    {M N : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage φ.geometric).obj R))}
    (f : M ⟶ N) :
    (moduleInverseImage φ.geometric R).map
      ((moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).map f) ≫
      moduleInverseImageDirectImageCounitApp φ N =
      moduleInverseImageDirectImageCounitApp φ M ≫ f := by
  -- Compare the two sheaf-of-modules morphisms on underlying sections.
  ext V x
  -- The counit components are the geometric adjunction counit, applied to the
  -- underlying sheaves of types, so naturality is counit naturality.
  let Y :=
    SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
  let uf : Y.obj M ⟶ Y.obj N := Y.map f
  have hnat := φ.geometric.adj.counit.naturality uf
  set_option backward.isDefEq.respectTransparency false in
  change
    (φ.geometric.adj.counit.app (Y.obj N)).hom.app V
        ((φ.geometric.L.map (φ.geometric.R.map uf)).hom.app V x) =
      uf.hom.app V ((φ.geometric.adj.counit.app (Y.obj M)).hom.app V x)
  have hsec :
      (φ.geometric.L.map (φ.geometric.R.map uf)).hom.app V ≫
          (φ.geometric.adj.counit.app (Y.obj N)).hom.app V =
        (φ.geometric.adj.counit.app (Y.obj M)).hom.app V ≫ uf.hom.app V :=
    congr_arg
      (fun t : (φ.geometric.R ⋙ φ.geometric.L).obj (Y.obj M) ⟶ Y.obj N => t.hom.app V) hnat
  calc
    (φ.geometric.adj.counit.app (Y.obj N)).hom.app V
        ((φ.geometric.L.map (φ.geometric.R.map uf)).hom.app V x) =
      ((φ.geometric.L.map (φ.geometric.R.map uf)).hom.app V ≫
        (φ.geometric.adj.counit.app (Y.obj N)).hom.app V) x := rfl
    _ = ((φ.geometric.adj.counit.app (Y.obj M)).hom.app V ≫ uf.hom.app V) x :=
      types_congr_hom hsec x
    _ = uf.hom.app V ((φ.geometric.adj.counit.app (Y.obj M)).hom.app V x) := rfl

end CategoryTheory.Sheaf
