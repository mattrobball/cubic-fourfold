module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalCharts

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartAtlasIdentity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.equivariantIdentity

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartActionIdentity {U B : Scheme.{0}} (ground : U ⟶ B)
    {M G : QuasicoherentSheaf U} (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)
    {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : Bicategory.Equivalence (conormalTranslationQuotient d).X.toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{1, 0} π source))
    (act : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase (schemeStackMap ground))
    (ha : act = quotientScalarAction ground d hG) :
    let Q := conormalTranslationQuotient d
    let atlas := (conormalTranslationQuotient_chartAtlas d hG).choose
    ∃
      (φ : StackOver.Hom (Q) Q)
      (tr : HodgeAtoms.Cones.EquivariantMorphism (act)
        (quotientScalarAction (ground) d hG))
      (α : Bicategory.Equivalence Q.X.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{1, 0} π source)),
      isConormalQuotientAtlasAlong d (Q) (atlas) φ ∧
      tr.φ = φ.left ∧
      Nonempty ((show (Q).X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} π source from
          φ.left ≫ α.hom) ≅ (e).hom) ∧
      atlas ≫ φ.left = (conormalTranslationQuotient_chartAtlas d hG).choose ≫
        𝟙 Q.X.toSchPseudofunctor := by
  subst act
  obtain ⟨tr, ht⟩ := HodgeAtoms.Cones.exists_equivariantIdentity (quotientScalarAction ground d hG)
  exact ⟨𝟙 (StackOver.toOver (conormalTranslationQuotient d)), tr, e,
    chartAtlasAlongIdentity d hG, ht, ⟨Bicategory.leftUnitor _⟩, rfl⟩

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem normalCharts_scalarComparison {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (_smoothS : IsSmoothOver S)
    (_finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (_finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (_pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (_relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (_joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let shared := normalCharts F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    ∀ c : RelativeConeEmbeddingChart p,
    letI := c.isClosedImmersion
    let d : c.i.conormal ⟶ shared.cotangent c := ⟨shared.differential c⟩
    let Q := conormalTranslationQuotient d
    ∃ (hG : Scheme.Modules.isFiniteLocallyFree c.U (shared.cotangent c).obj)
      (φ : StackOver.Hom (shared.quotient c) Q)
      (tr : HodgeAtoms.Cones.EquivariantMorphism (shared.quotientAction c)
        (quotientScalarAction (shared.ground c) d hG))
      (α : Bicategory.Equivalence Q.X.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{1, 0} shared.projection c.toSource)),
      isConormalQuotientAtlasAlong d (shared.quotient c) (shared.atlas c) φ ∧
      tr.φ = φ.left ∧
      Nonempty ((show (shared.quotient c).X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} shared.projection c.toSource from
          φ.left ≫ α.hom) ≅ (shared.equivalence c).hom) ∧
      shared.atlas c ≫ φ.left = (conormalTranslationQuotient_chartAtlas d hG).choose ≫
        𝟙 Q.X.toSchPseudofunctor := by
  refine fun c => ?_
  let D := chartCoefficients hS a c
  refine ⟨D.choose_spec.choose_spec.1, ?_⟩
  exact chartActionIdentity _ D.choose_spec.choose D.choose_spec.choose_spec.1
    (X := (StackOver.ofSlice F hF hStk).X)
    (N := (normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver
      _relativeDM A charts _joint a).1)
    _ c.toSource
    ((chartEquiv F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver
      _relativeDM A charts _joint a).2.1 c) _
    (chartEquiv_quotientAction F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver
      _relativeDM A charts _joint a c)

end CotangentLocal
end HodgeAtoms.Stack
