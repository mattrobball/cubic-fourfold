module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and sheaves of S-modules M and N, the sectionwise R(V)-linear morphism from the presheaf tensor product (φ_*M).val ⊗ (φ_*N).val to (φ_*(M ⊗ N)).val over V. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_presheaf_app"]
noncomputable def moduleDirectImageLaxMonoidalMuPresheafApp
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf S))
    (V : Cᵒᵖ) :
    (((moduleDirectImage φ).obj M).val ⊗ ((moduleDirectImage φ).obj N).val).obj V ⟶
      ((moduleDirectImage φ).obj (M ⊗ N)).val.obj V :=
  ModuleCat.ofHom
    (X := (((moduleDirectImage φ).obj M).val ⊗ ((moduleDirectImage φ).obj N).val).obj V)
    (Y := ((moduleDirectImage φ).obj (M ⊗ N)).val.obj V)
    (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear φ M N V))

end CategoryTheory.Sheaf
