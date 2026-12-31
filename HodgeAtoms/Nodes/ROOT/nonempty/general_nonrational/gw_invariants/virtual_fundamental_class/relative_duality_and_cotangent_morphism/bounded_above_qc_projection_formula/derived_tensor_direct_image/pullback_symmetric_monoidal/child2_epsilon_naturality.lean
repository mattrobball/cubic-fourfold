module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the sectionwise additive-group morphisms underlying moduleDirectImageRingMap φ commute with restriction maps of the underlying abelian presheaves of the monoidal units. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon_naturality"]
theorem moduleDirectImageLaxMonoidalEpsilonNaturality
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    {V W : Cᵒᵖ} (g : V ⟶ W) :
    ((𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).val.presheaf.map g) ≫
      (forget₂ RingCat.{w} AddCommGrpCat.{w}).map ((moduleDirectImageRingMap φ).hom.app W) =
    (forget₂ RingCat.{w} AddCommGrpCat.{w}).map ((moduleDirectImageRingMap φ).hom.app V) ≫
      (((moduleDirectImage φ).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).val.presheaf.map g) := by
  have hR :
      ((𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).val.presheaf.map g) =
        (forget₂ RingCat.{w} AddCommGrpCat.{w}).map ((ringCatSheaf R).obj.map g) := by
    set_option backward.isDefEq.respectTransparency false in rfl
  have hS :
      (((moduleDirectImage φ).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).val.presheaf.map g) =
        (forget₂ RingCat.{w} AddCommGrpCat.{w}).map
          ((ringCatSheaf ((ringedDirectImage φ.geometric).obj S)).obj.map g) := by
    set_option backward.isDefEq.respectTransparency false in rfl
  have hnat := congrArg ((forget₂ RingCat.{w} AddCommGrpCat.{w}).map)
    ((moduleDirectImageRingMap φ).hom.naturality g)
  simp only [Functor.map_comp] at hnat
  rw [hR, hS]
  exact hnat

end CategoryTheory.Sheaf
