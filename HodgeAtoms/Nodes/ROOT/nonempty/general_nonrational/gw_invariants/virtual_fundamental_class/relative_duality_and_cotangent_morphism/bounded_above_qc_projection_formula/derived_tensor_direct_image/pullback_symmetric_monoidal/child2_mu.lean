module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_presheaf_naturality

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and sheaves of S-modules M and N, the lax monoidal tensor comparison morphism φ_*M ⊗ φ_*N ⟶ φ_*(M ⊗ N) obtained by sheafification adjunction from the presheaf tensor map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu"]
noncomputable def moduleDirectImageLaxMonoidalMu
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf S)) :
    (moduleDirectImage φ).obj M ⊗ (moduleDirectImage φ).obj N ⟶
      (moduleDirectImage φ).obj (M ⊗ N) :=
  (((moduleDirectImage φ).obj M).tensorUnderlyingIso ((moduleDirectImage φ).obj N)).hom ≫
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv
      (((moduleDirectImage φ).obj M).val ⊗ ((moduleDirectImage φ).obj N).val)
      ((moduleDirectImage φ).obj (M ⊗ N))).symm
      { app V := moduleDirectImageLaxMonoidalMuPresheafApp φ M N V
        naturality {_ _} g := private moduleDirectImageLaxMonoidalMuPresheafNaturality φ M N g }

end CategoryTheory.Sheaf
