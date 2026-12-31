module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon_naturality

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the natural transformation of underlying abelian presheaves from the monoidal unit of R-modules to the direct image of the monoidal unit of S-modules induced by moduleDirectImageRingMap φ. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon_phi"]
noncomputable def moduleDirectImageLaxMonoidalEpsilonPhi
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).val.presheaf ⟶
      ((moduleDirectImage φ).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).val.presheaf where
  app V := (forget₂ RingCat.{w} AddCommGrpCat.{w}).map ((moduleDirectImageRingMap φ).hom.app V)
  naturality _ _ g := private moduleDirectImageLaxMonoidalEpsilonNaturality φ g

end CategoryTheory.Sheaf
