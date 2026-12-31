module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.cotangentNormalSheafLocalCore
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts_normal_algebraic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The normal stack of the chart model chosen by `cotangentNormalSheafLocalCore` is an algebraic stack. -/
@[blueprint "intrinsic_cone_effective_descent_algebraic"]
theorem intrinsicConeNormalAlgebraic {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    IsAlgebraicStack (cotangentNormalSheafLocalCore F hF hStk site hDM S hS smoothS finiteS p
      finiteX pOver relativeDM A charts joint a).choose.normal := by
  have key : ∀ m : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase,
      (∀ c, m.HasScalarPresentation c) → IsAlgebraicStack m.normal := fun m hm =>
    cotangentNormalSheafCharts_normal_isAlgebraicStack F hF hStk S p
      (fun T t x => let ⟨j, R, y, h⟩ := joint T t x; ⟨charts j, R, y, h⟩) hDM m hm
  -- Keep the chosen chart model opaque: only its scalar presentations are used.
  have modelSpec := Exists.choose_spec (cotangentNormalSheafLocalCore F hF hStk site hDM S hS
    smoothS finiteS p finiteX pOver relativeDM A charts joint a)
  exact key _ modelSpec.2.1

end HodgeAtoms.Stack
