module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_triangles

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the adjunction between moduleInverseImage φ.geometric R and identity-structure moduleDirectImage assembled from the geometric module unit, counit, and triangle identities. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction"]
noncomputable def moduleInverseImageDirectImageAdjunction
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    moduleInverseImage φ.geometric R ⊣
      moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ } :=
  Adjunction.mkOfUnitCounit
    { unit := moduleInverseImageDirectImageUnit φ
      counit := moduleInverseImageDirectImageCounit φ
      left_triangle := (moduleInverseImageDirectImageTriangles φ).1
      right_triangle := (moduleInverseImageDirectImageTriangles φ).2 }

end CategoryTheory.Sheaf
