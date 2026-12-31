module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_counit_naturality

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the counit natural transformation from identity-structure moduleDirectImage followed by moduleInverseImage φ.geometric R to the identity functor on sheaves of f⁻¹R-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_counit"]
noncomputable def moduleInverseImageDirectImageCounit
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ } ⋙
      moduleInverseImage φ.geometric R) ⟶
      𝟭 (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage φ.geometric).obj R))) where
  app M := moduleInverseImageDirectImageCounitApp φ M
  naturality {_ _} f := private moduleInverseImageDirectImageCounitNaturality φ f

end CategoryTheory.Sheaf
