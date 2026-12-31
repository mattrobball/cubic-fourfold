module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat.base_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
  {W : Scheme.{0}} (wW : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X)
  (hwW : IsRepresentableWith (HoldsViaSome @Etale) wW)

/-- The point of the big flat site given by an étale chart is isomorphic to the given point over the
chart scheme, and the points given by the opens of the chart scheme lie over those opens,
compatibly with inclusions of opens. -/
theorem exists_opensPoints (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((wW.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW)) :
    let q : SchemeCharts(sliceExtension F) ⥤ F.CoGrothendieck := schemeChartToBigFlat F
    let A : W.Opens ⥤ SchemeCharts(sliceExtension F) := opensCharts hDM wW hwW
    let a : ∀ U : W.Opens, A.obj U ⟶ schemeChart wW hwW := opensChartsArrow hDM wW hwW
    ∃ (γ : q.obj (schemeChart wW hwW) ≅ (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))
      (h : ∀ B : SchemeCharts(sliceExtension F), (totalProj F).obj (q.obj B) = B.U)
      (_ : ∀ U : W.Opens, (totalProj F).map (q.map (a U) ≫ γ.hom) = eqToHom (h (A.obj U)) ≫ U.ι),
      ∀ {U V : W.Opens} (i : U ⟶ V),
        (totalProj F).map (q.map (A.map i)) =
          eqToHom (h (A.obj U)) ≫ W.homOfLE i.le ≫ eqToHom (h (A.obj V)).symm := by
  intro q A a
  obtain ⟨h, hmap⟩ := schemeChartToBigFlat_base_map F
  obtain ⟨i0⟩ := hyW
  obtain ⟨γ, hγ⟩ := exists_point_iso_of_fibre_iso F cW yW _ i0
  refine ⟨γ, h, ?_, ?_⟩
  · intro U
    refine ((totalProj F).map_comp (q.map (a U)) γ.hom).trans ?_
    refine (congrArg₂ (fun x y => x ≫ y) (hmap (a U)) hγ).trans ?_
    refine (congrArg (fun k : U.toScheme ⟶ W => (eqToHom (h (A.obj U)) ≫ k ≫
      eqToHom (h (schemeChart wW hwW)).symm) ≫ eqToHom (h (schemeChart wW hwW)))
        (opensChartsArrow_preimage hDM wW hwW U)).trans ?_
    simp
  · intro U V i
    refine (hmap (A.map i)).trans ?_
    exact congrArg (fun k : U.toScheme ⟶ V.toScheme => eqToHom (h (A.obj U)) ≫ k ≫
      eqToHom (h (A.obj V)).symm) (opensCharts_map_preimage hDM wW hwW i)

end HodgeAtoms.Stack
