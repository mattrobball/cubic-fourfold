module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_unit_naturality

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the unit natural transformation from the identity functor on sheaves of R-modules to moduleInverseImage φ.geometric R followed by identity-structure moduleDirectImage. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_unit"]
noncomputable def moduleInverseImageDirectImageUnit
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    𝟭 (SheafOfModules.{w} (ringCatSheaf R)) ⟶
      moduleInverseImage φ.geometric R ⋙
        moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ } where
  app M := moduleInverseImageDirectImageUnitApp φ M
  naturality {_ _} f := private moduleInverseImageDirectImageUnitNaturality φ f

end CategoryTheory.Sheaf
