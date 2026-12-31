module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- For the sheaf tensor product from `TauCeti.SheafOfModules.monoidalCategory`,
morphisms out of it are determined by their values on pure tensors. -/
@[blueprint "module_tensor_pairing_hom_injective"]
theorem moduleTensorPairingHomInjective {E : Type w} [Category.{w} E]
    {T : GrothendieckTopology E}
    [T.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify T AddCommGrpCat.{w}] [T.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (A : Sheaf T CommRingCat.{w})
    {X Y P : SheafOfModules.{w} (ringCatSheaf A)} :
    letI : MonoidalCategory (SheafOfModules.{w} (ringCatSheaf A)) :=
      TauCeti.SheafOfModules.monoidalCategory A
    Function.Injective (fun h : X ⊗ Y ⟶ P =>
      moduleTensorBilinearSheafMap A X Y ≫
        (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
          sheafCompose T (forget AddCommGrpCat.{w})).map h) := by
  intro p q hpq
  have adjEq :
      TauCeti.SheafOfModules.sheafificationForgetAdjunction A =
        PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf A).obj) := by
    apply Adjunction.ext_counit
    ext P
    rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app,
      TauCeti.SheafOfModules.sheafificationIso_hom]
  apply TauCeti.SheafOfModules.tensor_hom_ext (R := A)
  rw [TauCeti.SheafOfModules.forget_μ, adjEq]
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact congrArg (fun k => k.hom.app W (x, y)) hpq

end CategoryTheory.Sheaf
