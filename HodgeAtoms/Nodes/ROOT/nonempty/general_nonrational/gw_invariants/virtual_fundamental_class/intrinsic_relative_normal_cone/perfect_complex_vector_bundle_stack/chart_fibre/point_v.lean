module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Whiskering
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.chart_point_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_v0

/-!
# The isomorphism `v` with `AsSmall.up`

From the isomorphism `v₀` of total functors, whiskering by `AsSmall.up` and cancelling the
`AsSmall.down ⋙ AsSmall.up` counit gives the natural isomorphism of total functors with
`AsSmall.up` absorbed into the slice-extension comparison.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- The total functor `M wW ⋙ (C F ⋙ AsSmall.up)` is naturally isomorphic to
`D ⋙ θ ⋙ Over.forget YW`. -/
theorem chartFibreProduct_v
    {S W : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (wW : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X)
    (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((wW.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW))
    (hz : IsTerminal (⟨W, ⟨⟨𝟙 W⟩⟩⟩ : (schemeStack W).toSchPseudofunctor.CoGrothendieck)) :
    Nonempty ((Pseudofunctor.CoGrothendieck.map wW ⋙
        (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1})) ≅
      (((Over.equivalenceOfIsTerminal hz).inverse ⋙
          Over.post (X := (⟨W, ⟨⟨𝟙 W⟩⟩⟩ :
            (schemeStack W).toSchPseudofunctor.CoGrothendieck))
            (Pseudofunctor.CoGrothendieck.forget
              (schemeStack W).toSchPseudofunctor)) ⋙
        (chartPointFunctor F cW yW ⋙
          Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))))) := by
  obtain ⟨v₀⟩ := chartFibreProduct_v0 F hF hStk wW cW yW hyW hz
  let M := Pseudofunctor.CoGrothendieck.map wW
  let CF := sliceExtensionTotalComparison F
  let D : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ Over W :=
    (Over.equivalenceOfIsTerminal hz).inverse ⋙
      Over.post (X := (⟨W, ⟨⟨𝟙 W⟩⟩⟩ :
        (schemeStack W).toSchPseudofunctor.CoGrothendieck))
        (Pseudofunctor.CoGrothendieck.forget
          (schemeStack W).toSchPseudofunctor)
  let K : Over W ⥤ AsSmall.{1} F.CoGrothendieck :=
    chartPointFunctor F cW yW ⋙
      Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))
  refine ⟨?_⟩
  exact (Functor.associator M CF AsSmall.up.{0, 1, 1}).symm ≪≫
    Functor.isoWhiskerRight v₀ AsSmall.up ≪≫
    Functor.associator (D ⋙ K) AsSmall.down AsSmall.up ≪≫
    Functor.isoWhiskerLeft (D ⋙ K)
      (AsSmall.equiv (C := F.CoGrothendieck)).counitIso ≪≫
    Functor.rightUnitor (D ⋙ K)

end HodgeAtoms.Stack
