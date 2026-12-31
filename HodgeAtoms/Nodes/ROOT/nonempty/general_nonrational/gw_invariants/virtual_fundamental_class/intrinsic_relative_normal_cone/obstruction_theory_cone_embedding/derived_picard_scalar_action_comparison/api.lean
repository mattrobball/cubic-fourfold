module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.linear_picard_site_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- Unfolding of `ComparesDerivedPicardScalarActionWith` to its site-equivalence data. -/
theorem comparesDerivedPicardScalarActionWith_iff
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))))
    {V : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X}
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X V π
      (StackOver.ofSlice F hF hStk).toBase)
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (zeroP : PicardZeroData P)
    (model : V.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) P) :
    ComparesDerivedPicardScalarActionWith F hF hStk site d action P zeroP model linearFlat ↔
    let O := FlatRing(site)
    let moduleLinear := (@moduleQuotient_linearPicard _ _ _ O _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        ((FlatTopology(F, site)).over U))
      _ _ d.hom).choose
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    let forgetBig := Pseudofunctor.CoGrothendieck.forget Fbig
    let Jbig := forgetBig.inducedTopology (Scheme.fppfTopology.over Base)
    let Rbase := (commRingSheafUniverseLift.{1, 0, 0, 1}
      (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj
    ∃ (eSite : Fbig.CoGrothendieck ≌ AsSmall.{1} F.CoGrothendieck)
      (hR : Presheaf.IsSheaf Jbig (forgetBig.op ⋙ Rbase))
      (rSite : forgetBig.op ⋙ Rbase ≅ eSite.functor.op ⋙ O.obj)
      (hSite : eSite.functor.inducedTopology (FlatTopology(F, site)) = Jbig),
      eSite.functor ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F = forgetBig ∧
      let Pic := eSite.functor.op.toPseudofunctor.comp P
      MatchesPicardZero linearFlat zeroP ∧
      hasLinearPicardEquivalence linearFlat moduleLinear ∧
      let linearPicard :=
        (linearPicard_siteEquivalence eSite hSite ⟨_, hR⟩ O rSite P linearFlat).choose
      let projection := totalStackProj Pic
      ∃ nativeModel : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck,
        Nonempty (nativeModel.functor ⋙ totalStackComparison (X := Fbig) Pic ⋙
          coGrothendieckPrecomp eSite.functor P ≅ model.functor) ∧
        Nonempty (nativeModel.functor ⋙ Pseudofunctor.CoGrothendieck.map projection ≅
          Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F ⋙
            AsSmall.up ⋙ eSite.inverse) ∧
        comparesIntrinsicConeScalarAction action linearPicard
          (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ eSite.inverse) nativeModel := by
  unfold ComparesDerivedPicardScalarActionWith
  exact Iff.rfl

set_option cleanup.letToHave false in
/-- Unfolding of `ComparesDerivedPicardScalarAction` to its linear-structure witness. -/
theorem comparesDerivedPicardScalarAction_iff
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))))
    {V : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X}
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X V π
      (StackOver.ofSlice F hF hStk).toBase)
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (zeroP : PicardZeroData P)
    (model : V.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck) :
    ComparesDerivedPicardScalarAction F hF hStk site d action P zeroP model ↔
    ∃ linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) P,
      ComparesDerivedPicardScalarActionWith F hF hStk site d action P zeroP model linearFlat := by
  unfold ComparesDerivedPicardScalarAction
  exact Iff.rfl

end HodgeAtoms.Stack
