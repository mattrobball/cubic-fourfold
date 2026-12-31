module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_scalar_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.image_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_assembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.cotangentNormalSheafLocalCore
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_cocycle_public.RelativeConeComparisonCocycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_witness_public.RelativeConeCanonicalComparisonWitnessData
@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- The local cone quotients embed equivariantly in the cotangent normal sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack"]
theorem localConeClosedSubstack {Base : Scheme.{0}}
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
    (relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (Apres : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    ∃ data : (Σ model : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase,
        RelativeConeLocalInclusions model),
      data.1 = (cotangentNormalSheafLocalCore F hF hStk site hDM S hS smoothS finiteS p finiteX
        pOver relativeDM Apres charts joint a).choose ∧
      let model := data.1
      let chartQ := data.2.chartQ
      let Q := data.2.Q
      let eQ := data.2.eQ
      let ι := data.2.inclusion
      let coneAction := data.2.action
      let inclAction := data.2.equivariantInclusion
      let j := data.2.j
      (∀ c, chartQ c = (existsRelativeConeChartQuotient hS c a).choose) ∧
      (∀ c, (inclAction c).φ = ι c ∧ (j c).φ = (inclAction c).φ ≫ (model.equivariant c).φ ∧
        IsClosedImmersion (X := (Q c).X) (Y := twoFibreProductStack model.projection c.toSource)
          (j c).φ ∧ chartClosedImmersionData model c (chartQ c) (Q c) (eQ c) (ι c)) ∧
      (∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X}
        (b c : RelativeConeChartLift (p := p) w),
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b.chart).φ
          (coneNormalOver model.projection b)) =
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j c.chart).φ
          (coneNormalOver model.projection c))) ∧
      (∀ {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X}
        (r : W' ⟶ W) (hr : Etale r) (b : RelativeConeChartLift (p := p) w),
        coneRefinementData model.projection Q (fun c => (j c).φ) b r hr) := by
  -- Keep the chosen model opaque: its defining theorem has a very large conclusion.
  have opaqueModel : ∀ {α : Type _} {β : α → Type _} {P : α → Prop}
      {R : (Σ m, β m) → Prop} (c : α), P c →
      (∀ m, P m → ∃ d : Σ m, β m, d.1 = m ∧ R d) → ∃ d : Σ m, β m, d.1 = c ∧ R d :=
    fun c hc k => k c hc
  have modelSpec := Exists.choose_spec (cotangentNormalSheafLocalCore F hF hStk site hDM
    S hS smoothS finiteS p finiteX pOver relativeDM Apres charts joint a)
  refine opaqueModel (P := fun m => m.targetAtlas = a ∧ (∀ c, m.HasScalarPresentation c) ∧
      m.HasChartTransitions) _
    ⟨modelSpec.1, modelSpec.2.1, modelSpec.2.2.1⟩ (fun model ⟨hAtlas, hScalar, hTrans⟩ => ?_)
  obtain ⟨loc, hq, he, hr⟩ := localConeClosedSubstackImages (S := S) hS a model hAtlas hScalar hTrans
  exact ⟨⟨model, loc⟩, rfl, hq, fun c =>
    ⟨loc.equivariantInclusionMap c, loc.jMap c, loc.jClosedImmersion c,
      loc.chartClosedImmersion c⟩, he, hr⟩

end HodgeAtoms.Stack
