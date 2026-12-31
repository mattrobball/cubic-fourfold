module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap

/-! # The termwise dual of a two-term complex and the counit -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe w

/-- For a morphism `g` of ringed topoi and a map `d : M ⟶ G` of modules on its source: the
identification of the signed dual of the complex of `d`, in degrees minus one and zero, with the
complex of the dual of `d`, in degrees zero and one, which is the identity in degree zero and minus
the identity in degree one, together with the map from the pullback of the complex of the direct image
of `d` to the complex of `d` given by the counit in both degrees. -/
@[blueprint "two_term_dual_data"]
structure TwoTermDualData
  {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : Sheaf.RingedToposMorphism R S)
    [(Sheaf.modulePullback R S g).Additive]
    {M G : SheafOfModules.{w} (ringCatSheaf S)} (d : M ⟶ G) where
  /-- The identification of the signed dual with the complex of the dual map. -/
  dualIso : (sheafCochainDual S).obj
      (op ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).obj (Arrow.mk d))) ≅
    (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj
      (Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map d.op))
  /-- The map given by the counit in both degrees. -/
  counitChain : ((Sheaf.modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj
        (Arrow.mk ((Sheaf.moduleDirectImage g).map d))) ⟶
    (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).obj (Arrow.mk d)
  /-- In degree zero the identification is the identity. -/
  dualIso_zero : dualIso.hom.f 0 =
    (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 0).hom ≫
      (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map
        (HomologicalComplex.doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
          (by decide)).inv.op ≫
      (HomologicalComplex.doubleXIso₀ (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map d.op)).hom
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).inv
  /-- In degree one the identification is minus the identity. -/
  dualIso_one : dualIso.hom.f 1 =
    -((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1).hom ≫
      (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map
        (HomologicalComplex.doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).inv.op ≫
      (HomologicalComplex.doubleXIso₁ (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).map d.op)).hom
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)).inv)
  /-- In degree minus one the second map is the counit at `M`. -/
  counitChain_neg_one : (Sheaf.modulePullback R S g).map
      (HomologicalComplex.doubleXIso₀ ((Sheaf.moduleDirectImage g).map d)
        (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).inv ≫ counitChain.f (-1) ≫
      (HomologicalComplex.doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom =
    (Sheaf.modulePullbackDirectImageCounit R S g).app M
  /-- In degree zero the second map is the counit at `G`. -/
  counitChain_zero : (Sheaf.modulePullback R S g).map
      (HomologicalComplex.doubleXIso₁ ((Sheaf.moduleDirectImage g).map d)
        (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) (by decide)).inv ≫ counitChain.f 0 ≫
      (HomologicalComplex.doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
        (by decide)).hom =
    (Sheaf.modulePullbackDirectImageCounit R S g).app G

end HodgeAtoms.Stack
