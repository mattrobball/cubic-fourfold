module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_localcomparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_localalgebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hvSurj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_aux

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- Effective étale descent of the local normal-cone quotients of `localConeClosedSubstack`:
there is a closed subcone `C ↪ N` of the normal-sheaf stack, equivariant for a pointed
contracting affine-line action, whose restriction to every embedding chart is the given
local equivariant inclusion, and whose saturated image is described étale locally by the
saturated images of the chart inclusions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent"]
theorem intrinsicConeEffectiveDescent {Base : Scheme.{0}}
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
    let Xover := StackOver.ofSlice F hF hStk
    let X := Xover.X
    let baseMap := Xover.toBase
    let chartModel := localData.1
    let localInclusions := localData.2
    let N := chartModel.normal
    let πN := chartModel.projection
    let actN := chartModel.action
    ∃ (C : StackInGroupoids.{0}) (πC : StackInGroupoids.Hom C X)
      (ι : StackInGroupoids.Hom C N) (_hι : IsClosedImmersion ι)
      (actC : HodgeAtoms.Cones.PointedContractingA1Action X C πC baseMap)
      (incl : HodgeAtoms.Cones.EquivariantMorphism actC actN),
      incl.φ = ι ∧
      (∀ c : RelativeConeEmbeddingChart p,
        EquivariantConeChartRestriction incl c.toSource (chartModel.ground c)
          (chartModel.baseOver c) (localInclusions.j c)) ∧
      (∀ (T : Scheme.{0}) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
        (saturatedImage ι).prop ⟨op T⟩ z ↔
        ∃ R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T, ∀ i : R.I₀,
          let zᵢ := (N.toSchPseudofunctor.map (R.f i).op.toLoc).toFunctor.obj z
          ∃ (c : RelativeConeEmbeddingChart p)
            (y : (schemeStack c.U).toSchPseudofunctor.obj ⟨op (R.X i)⟩)
            (e : (πN.app ⟨op (R.X i)⟩).toFunctor.obj zᵢ ≅
              (c.toSource.app ⟨op (R.X i)⟩).toFunctor.obj y),
            (saturatedImage (localInclusions.j c).φ).prop ⟨op (R.X i)⟩ ⟨zᵢ, y, e⟩) := by
  intro Xover X baseMap chartModel localInclusions N πN actN
  have hOverlap {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X}
      (b c : RelativeConeChartLift (p := p) w) :=
    intrinsicConeEffectiveDescentLocalComparison F hF hStk
    site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A localData hLocalData b c
  have hZalg : IsAlgebraicStack N := intrinsicConeEffectiveDescentLocalNormalAlgebraic F hF
    hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A localData hLocalData
  obtain ⟨U0, cOf, hvSurj⟩ := intrinsicConeEffectiveDescentHvSurj F hF hStk S p joint hX
  have hXalg : IsAlgebraicStack X := hX.isAlgebraicStack
  exact intrinsicConeEffectiveDescentAux chartModel localInclusions hX hXalg hZalg
    hOverlap cOf hvSurj

end HodgeAtoms.Stack
