module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon_phi.api

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- On sections, the module map `moduleDirectImageLaxMonoidalEpsilon` agrees with its
underlying abelian-presheaf map `moduleDirectImageLaxMonoidalEpsilonPhi`. -/
@[blueprint "CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon_hom_app"]
theorem moduleDirectImageLaxMonoidalEpsilon_hom_app
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) (V : Cᵒᵖ)
    (x : (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).val.obj V) :
    ConcreteCategory.hom
        ((moduleDirectImageLaxMonoidalEpsilon φ).val.app V) x =
      ConcreteCategory.hom
        ((moduleDirectImageLaxMonoidalEpsilonPhi φ).app V) x := by
  rfl

/-- Forgetting the lax monoidal unit of module direct image to sheaves of types recovers
the Type-level image of the adjoint ring map of the structure map. -/
@[blueprint "CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon_forget_app"]
theorem moduleDirectImageLaxMonoidalEpsilon_forget_app
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) (V : Cᵒᵖ)
    (c : (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).val.obj V) :
    ((sheafCompose J (forget AddCommGrpCat.{w})).map
        ((SheafOfModules.toSheaf (ringCatSheaf R)).map
          (moduleDirectImageLaxMonoidalEpsilon φ))).hom.app V c =
      ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
          (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
            φ.structureMap)).hom.app V c := by
  refine (moduleDirectImageLaxMonoidalEpsilon_hom_app φ V c).trans ?_
  rw [moduleDirectImageLaxMonoidalEpsilonPhi_app, moduleDirectImageRingMap_def]
  rfl

end CategoryTheory.Sheaf
