module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.dmPresentationAugmentationCotangentBaseChange_isIso
public section
namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe w u


namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
theorem isIso_chartClosedBaseChange
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (cov : ∃ (r : (schemeStack A'.source.U).toSchPseudofunctor ⟶
        (twoFibreProductStack g A.source.map).toSchPseudofunctor)
      (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g A.source.map ≅ A'.source.map)
      (es : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g A.source.map ≅
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)),
      Bicategory.whiskerRightIso ex g ≪≫ P.sourceComm.symm =
        Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g A.source.map) g ≪≫
          Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} g A.source.map) ≪≫
            (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g A.source.map) A.source.map).symm ≪≫
              Bicategory.whiskerRightIso es A.source.map ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let cell : g ≫ idX ≅ idX' ≫ g :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hId A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hId' A'.source hX'
    let η := inducedEtaleRingedToposMorphism g hX hX'
    let cmp := (P.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose
    letI := cechSiteHasDerivedCategory (representedSmoothCech X' hX'.isAlgebraicStack A'.source)
    IsIso (ringedToposCotangentBaseChange.{u + 1} η (Ringed p) ε ε' (ringedToposIsoSymm cmp)) := by
  let I : RelativeDmCotangentPresentation (X := X') (S := X) g :=
    ⟨A.source, A'.source, P.sourceMap, P.sourceComm, cov⟩
  let H := (P.totalSquares hX hX' hS hS').2
  let cmp := H.choose_spec.choose_spec.choose
  exact dmPresentationAugmentationCotangentBaseChange_isIso hX' hX g I
    H.choose H.choose_spec.choose cmp (ringedToposIsoSymm cmp)
    (ringedToposIsoSymm_alpha cmp) H.choose_spec.choose_spec.choose_spec

end RelativeDmCotangentPresentationMap
end HodgeAtoms.Stack
