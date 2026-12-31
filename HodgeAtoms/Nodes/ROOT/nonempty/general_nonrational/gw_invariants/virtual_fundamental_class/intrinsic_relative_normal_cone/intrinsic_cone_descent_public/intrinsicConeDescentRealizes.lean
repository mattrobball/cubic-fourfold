module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_uniqueness

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- Effective descent and uniqueness of the intrinsic normal cone on the local cone data chosen by
`localConeClosedSubstack`. -/
theorem intrinsicConeDescentRealizes.{u₁, u₂} {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (localData : Σ chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase,
      RelativeConeLocalInclusions chartModel)
    (hLocalData : localData = (localConeClosedSubstack F hF hStk site hX S hS smoothS
      finiteS p finiteX pOver relativeDM A (fun c => c) joint a).choose) :
    ∃ (C : StackInGroupoids.{0})
      (πC : StackInGroupoids.Hom C (StackOver.ofSlice F hF hStk).X)
      (ι : StackInGroupoids.Hom C localData.1.normal) (_hι : IsClosedImmersion ι)
      (actC : HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
        C πC (StackOver.ofSlice F hF hStk).toBase),
      realizesIntrinsicConeDescent.{u₁, u₂} localData.1 localData.2 πC ι actC := by
  refine (intrinsicConeEffectiveDescent F hF hStk site S hS smoothS finiteS p pOver relativeDM
    finiteX joint a hX A localData hLocalData).elim fun C h3 => ?_
  refine h3.elim fun πC h3 => h3.elim fun ι h3 => h3.elim fun hι h3 => ?_
  refine h3.elim fun actC h3 => h3.elim fun incl h3 => ?_
  refine ⟨C, πC, ι, hι, actC, incl, h3.1, h3.2.1, h3.2.2, ?_, ?_⟩
  · intro C' πC' ι' hι' actC' incl' hIncl' hCharts'
    exact intrinsicConeUniqueness F hF hStk site S hS smoothS finiteS p pOver relativeDM
      finiteX joint a hX A localData hLocalData (fun c => c) (fun c => c) joint joint
      C' C πC' πC ι' ι actC' actC incl' incl hι' hι hIncl' h3.1 hCharts' h3.2.1
  · intro I₁ I₂ charts₁ charts₂ joint₁ joint₂ C₁ C₂ proj₁ proj₂ incl₁ incl₂ act₁ act₂
      eq₁ eq₂ h₁ h₂ heq₁ heq₂ hCharts₁ hCharts₂
    exact intrinsicConeUniqueness F hF hStk site S hS smoothS finiteS p pOver relativeDM
      finiteX joint a hX A localData hLocalData charts₁ charts₂ joint₁ joint₂
      C₁ C₂ proj₁ proj₂ incl₁ incl₂ act₁ act₂ eq₁ eq₂ h₁ h₂ heq₁ heq₂ hCharts₁ hCharts₂

end HodgeAtoms.Stack
