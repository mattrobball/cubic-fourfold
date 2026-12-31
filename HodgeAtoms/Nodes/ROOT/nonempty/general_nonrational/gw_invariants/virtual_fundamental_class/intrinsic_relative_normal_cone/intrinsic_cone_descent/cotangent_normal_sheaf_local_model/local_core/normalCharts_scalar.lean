module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalCharts

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarPresentation.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem normalCharts_scalar {Base : Scheme.{0}}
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
    ∀ c, shared.HasScalarPresentation c := by
  intro shared c
  letI := c.isClosedImmersion
  obtain ⟨hG, φ, tr, α, hφ, ht, hα, hat⟩ :=
    normalCharts_scalarComparison F hF hStk site hDM S hS _smoothS _finiteS p _finiteX
      _pOver _relativeDM A charts _joint a c
  let d : c.i.conormal ⟶ shared.cotangent c := ⟨shared.differential c⟩
  constructor
  refine ⟨φ, quotientScalarAction (shared.ground c) d hG, tr,
    quotientScalarModel (shared.ground c) d hG, ?_⟩
  suffices ∃ σ, normalChartScalarPresentation (X := (StackOver.ofSlice F hF hStk).X)
      (N := shared.normal) shared.projection c.toSource (shared.ground c) hG d
      (quotientScalarAction (shared.ground c) d hG) (quotientScalarModel (shared.ground c) d hG)
      (shared.atlas c ≫ φ.left) σ α by
    obtain ⟨σ, hs⟩ := this
    exact ⟨σ, α, hG, hφ, ht, hα, hs⟩
  rw [hat]
  exact quotientScalarPresentation (shared.ground c) d hG (N := shared.normal)
    (X := (StackOver.ofSlice F hF hStk).X) shared.projection c.toSource α

end CotangentLocal
end HodgeAtoms.Stack
