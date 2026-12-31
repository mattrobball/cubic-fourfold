module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon_phi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

set_option backward.isDefEq.respectTransparency false in
/-- For a ringed-topos morphism φ, the abelian presheaf morphism moduleDirectImageLaxMonoidalEpsilonPhi φ is R-linear on sections over every object V. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon_linearity"]
theorem moduleDirectImageLaxMonoidalEpsilonLinearity
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (V : Cᵒᵖ) (r : (ringCatSheaf R).obj.obj V)
    (x : (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).val.obj V) :
    (moduleDirectImageLaxMonoidalEpsilonPhi φ).app V (r • x) =
      r • (moduleDirectImageLaxMonoidalEpsilonPhi φ).app V x := by
  -- Sectionwise, the comparison is the additive map underlying the ring map.
  have happ :
      (moduleDirectImageLaxMonoidalEpsilonPhi φ).app V =
        (forget₂ RingCat.{w} AddCommGrpCat.{w}).map ((moduleDirectImageRingMap φ).hom.app V) :=
    rfl
  rw [happ]
  -- The underlying additive map is the ring homomorphism.
  have hhom (y : ↑((𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).val.obj V)) :
      (ConcreteCategory.hom ((forget₂ RingCat.{w} AddCommGrpCat.{w}).map
          ((moduleDirectImageRingMap φ).hom.app V))) y =
        ((moduleDirectImageRingMap φ).hom.app V).hom y := by
    rfl
  erw [hhom (r • x), hhom x]
  -- Reduce the monoidal unit to the ring as a module over itself.
  dsimp [SheafOfModules.unit, PresheafOfModules.unit] at x ⊢
  -- Target scalar multiplication along the ring map is multiplication by the image.
  rw [moduleDirectImageRingMap_def]
  exact (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
      (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
        φ.structureMap)).hom.app V).hom.map_mul r
    (show (ringCatSheaf R).obj.obj V from x)

end CategoryTheory.Sheaf
