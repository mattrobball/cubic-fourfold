module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_scalar_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_translation_quotient_is_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hvSurj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_cone_algebraic_joint
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The normal stack of any cotangent normal-sheaf chart model with a scalar presentation on
every chart is an algebraic stack, when the source is Deligne-Mumford and the relative
embedding charts are jointly surjective. -/
@[blueprint "cotangent_normal_sheaf_charts_normal_algebraic"]
theorem cotangentNormalSheafCharts_normal_isAlgebraicStack {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (S : StackOver Base)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (model : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (hScalar : ∀ c, model.HasScalarPresentation c) :
    IsAlgebraicStack model.normal := by
  obtain ⟨U0, cOf, hvSurj⟩ := intrinsicConeEffectiveDescentHvSurj F hF hStk S p joint hX
  have hj := HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_cone_algebraic_joint
    (fun ξ => (cOf ξ).U) (fun ξ => (cOf ξ).toSource) (fun ξ => (cOf ξ).etale) hvSurj
  have hfib : ∀ ξ, IsAlgebraicStack
      { toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.{1, 0} model.projection (cOf ξ).toSource
        isGroupoid := twoFibreProduct_isGroupoid.{0, 1} model.projection (cOf ξ).toSource
          model.normal.isGroupoid (schemeStack (cOf ξ).U).isGroupoid
        isStack := haveI := model.normal.isStack
          haveI := (StackOver.ofSlice F hF hStk).X.isStack
          haveI := (schemeStack (cOf ξ).U).isStack
          twoFibreProduct_isStack.{0, 1} Scheme.fppfTopology model.projection (cOf ξ).toSource } := by
    intro ξ
    obtain ⟨φ, action, transport, scale, atlasSection, α, hG, -⟩ :=
      (hScalar (cOf ξ)).presentation
    exact (isArtinStack_equivalence_invariant α).1
      (conormalTranslationQuotient_isAlgebraicStack _ hG)
  exact ⟨representable_of_etale_local hX.isAlgebraicStack _ _ (fun ξ => (cOf ξ).etale) hj
      model.projection hfib,
    nonempty_smoothAtlas_of_etale_local hX.isAlgebraicStack _ _ (fun ξ => (cOf ξ).etale) hj
      model.projection hfib⟩

end HodgeAtoms.Stack
