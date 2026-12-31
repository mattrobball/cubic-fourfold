module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear_naturality

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}

/-- For sheaves of S-modules M and N on (D, K), the canonical morphism of underlying sheaves of types from the product of the underlying type sheaves of M and N to the underlying type sheaf of M ⊗ N. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear"]
noncomputable def moduleTensorBilinearSheafMap
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : Sheaf K CommRingCat.{w})
    (M N : SheafOfModules.{w} (ringCatSheaf S)) :
    (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M ⊗
      (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N ⟶
      (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj (M ⊗ N) :=
  ObjectProperty.homMk
    { app U := ↾(fun x => ((M.tensorUnderlyingIso N).inv.val.app U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app (M.val ⊗ N.val)).app U
          (((SemiCartesianMonoidalCategory.fst
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N)).hom.app U x) ⊗ₜ[S.obj.obj U]
            ((SemiCartesianMonoidalCategory.snd
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N)).hom.app U x))))
      naturality _ _ f := private moduleTensorBilinearSheafMapNaturality S M N f }

end CategoryTheory.Sheaf
