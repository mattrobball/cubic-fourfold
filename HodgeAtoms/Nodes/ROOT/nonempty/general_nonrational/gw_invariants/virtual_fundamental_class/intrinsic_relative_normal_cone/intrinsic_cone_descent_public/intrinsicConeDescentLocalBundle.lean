module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_canonical.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_overlap_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentRealizes

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- Canonical chart properties and realized intrinsic cone descent on the local cone data chosen
by `localConeClosedSubstack`. -/
theorem intrinsicConeDescentLocalBundle.{u₁, u₂} {Base : Scheme.{0}}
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
    RelativeConeChartsCanonical S p localData.1 localData.2 hS a ∧
    ∃ (C : StackInGroupoids.{0})
      (πC : StackInGroupoids.Hom C (StackOver.ofSlice F hF hStk).X)
      (ι : StackInGroupoids.Hom C localData.1.normal) (_hι : IsClosedImmersion ι)
      (actC : HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
        C πC (StackOver.ofSlice F hF hStk).toBase),
      realizesIntrinsicConeDescent.{u₁, u₂} localData.1 localData.2 πC ι actC := by
  have hspec := (localConeClosedSubstack F hF hStk site hX S hS smoothS finiteS p finiteX pOver
    relativeDM A (fun c => c) joint a).choose_spec
  have hmodel := (cotangentNormalSheafLocalCore F hF hStk site hX S hS smoothS finiteS p finiteX
    pOver relativeDM A (fun c => c) joint a).choose_spec
  have hAtlas0 : (localConeClosedSubstack F hF hStk site hX S hS smoothS finiteS p finiteX pOver
      relativeDM A (fun c => c) joint a).choose.1.targetAtlas = a := by
    rw [hspec.1]
    exact hmodel.1
  have hCanon0 : RelativeConeChartsCanonical S p
      (localConeClosedSubstack F hF hStk site hX S hS smoothS finiteS p finiteX pOver
        relativeDM A (fun c => c) joint a).choose.1
      (localConeClosedSubstack F hF hStk site hX S hS smoothS finiteS p finiteX pOver
        relativeDM A (fun c => c) joint a).choose.2 hS a :=
    RelativeConeChartsCanonical.intro hAtlas0 hspec.2.1
      ((relativeConeChartOverlapClause_iff S p _ _ hS a).mpr hspec.2.2.2)
  have hCanon : RelativeConeChartsCanonical S p localData.1 localData.2 hS a :=
    Eq.mpr (congrArg (fun d : Σ chartModel : CotangentNormalSheafCharts p
          (StackOver.ofSlice F hF hStk).toBase, RelativeConeLocalInclusions chartModel =>
        RelativeConeChartsCanonical S p d.1 d.2 hS a) hLocalData) hCanon0
  exact ⟨hCanon,
    intrinsicConeDescentRealizes.{u₁, u₂} F hF hStk site S hS smoothS finiteS p pOver
      relativeDM finiteX joint a hX A localData hLocalData⟩

end HodgeAtoms.Stack
