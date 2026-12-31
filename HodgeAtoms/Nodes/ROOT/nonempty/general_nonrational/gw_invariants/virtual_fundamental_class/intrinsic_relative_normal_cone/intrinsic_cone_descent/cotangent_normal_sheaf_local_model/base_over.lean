module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chart source map lies over the ground map to the base scheme. -/
noncomputable def cotangentNormalBaseOver {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    {S : StackInGroupoids.{0}}
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    ∀ chart : RelativeConeEmbeddingChart p,
      let sameScheme : (AsSmall.down.obj
          ((((schemeChartToBigFlat F) ⋙ AsSmall.up).obj
            (normalSheafChartEtaleObject chart)))).base.left = chart.U :=
        ((normalSheafChartEtaleObject chart).toX.app ⟨op chart.U⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
      let ground : chart.U ⟶ Base := eqToHom sameScheme.symm ≫
        (AsSmall.down.obj ((((schemeChartToBigFlat F) ⋙ AsSmall.up).obj
          (normalSheafChartEtaleObject chart)))).base.hom
      ((chart.toSource :
        (schemeStack chart.U).toSchPseudofunctor ⟶
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) ≫
        (StackOver.ofSlice F hF hStk).toBase :
        (schemeStack chart.U).toSchPseudofunctor ⟶
          (schemeStack Base).toSchPseudofunctor) ≅
      (schemeStackMap ground :
        (schemeStack chart.U).toSchPseudofunctor ⟶
          (schemeStack Base).toSchPseudofunctor) := by
  intro chart sameScheme ground
  have hobj : ∀ (T : Scheme.{0}) (t : T ⟶ chart.U),
      ((((chart.toSource :
        (schemeStack chart.U).toSchPseudofunctor ⟶
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) ≫
        (StackOver.ofSlice F hF hStk).toBase :
        (schemeStack chart.U).toSchPseudofunctor ⟶
          (schemeStack Base).toSchPseudofunctor).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) =
        (⟨⟨t ≫ ground⟩⟩ :
          (schemeStack Base).toSchPseudofunctor.obj ⟨op T⟩) := by
    intro T t
    have hid : ((normalSheafChartEtaleObject chart).toX.app ⟨op chart.U⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 chart.U))) =
        (chart.toSource.app ⟨op chart.U⟩).toFunctor.obj ⟨⟨𝟙 chart.U⟩⟩ := rfl
    have hiso := (chart.toSource.naturality t.op.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 chart.U)))
    have hga : ∀ {T : Scheme.{0}} (a : (totalProj F).Fiber T),
        SliceExtension.g a = eqToHom a.2.symm ≫ a.1.base.hom := by
      intro T a
      obtain ⟨A, hA⟩ := a
      rcases A with ⟨B, x⟩
      change B.left = T at hA
      cases hA
      cases B
      show SliceExtension.g (SliceExtension.mk _ _) = _
      rw [SliceExtension.mk_g]
      simp
    have hground : ground =
        SliceExtension.g ((chart.toSource.app ⟨op chart.U⟩).toFunctor.obj ⟨⟨𝟙 chart.U⟩⟩) := by
      rw [hga]
      exact rfl
    have hg : SliceExtension.g ((chart.toSource.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) =
        t ≫ SliceExtension.g
          ((chart.toSource.app ⟨op chart.U⟩).toFunctor.obj ⟨⟨𝟙 chart.U⟩⟩) := by
      have h1 : SliceExtension.g ((chart.toSource.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) =
          SliceExtension.g (((sliceExtension F).map t.op.toLoc).toFunctor.obj
            ((chart.toSource.app ⟨op chart.U⟩).toFunctor.obj ⟨⟨𝟙 chart.U⟩⟩)) :=
        SliceExtension.g_eq_of_hom hiso
      rwa [sliceExtension_map_obj, SliceExtension.pullObj_g] at h1
    show ((StackOver.ofSlice F hF hStk).toBase.app ⟨op T⟩).toFunctor.obj
        ((chart.toSource.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) = ⟨⟨t ≫ ground⟩⟩
    rw [← SliceExtension.mk_eta ((chart.toSource.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩),
      StackOver.ofSlice_toBase_mk, hg, hground]
  have hsub : ∀ (c : LocallyDiscrete Schemeᵒᵖ)
      ⦃x y : ((schemeStack Base).toSchPseudofunctor.obj c)⦄ (f g : x ⟶ y), f = g := by
    intro c x y f g
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    rfl
  refine Pseudofunctor.StrongTrans.isoMk (fun a => ?_) ?_
  · apply eqToIso
    apply CategoryTheory.Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun X => ?_) ?_
    · obtain ⟨⟨t⟩⟩ := X
      exact hobj a.as.unop t
    · intro X Y f
      obtain ⟨⟨s⟩⟩ := X
      obtain ⟨⟨t⟩⟩ := Y
      obtain ⟨f⟩ := f
      obtain rfl : s = t := f
      exact hsub a _ _
  · intro a b f
    ext ⟨⟨t⟩⟩
    exact hsub b _ _

end HodgeAtoms.Stack
