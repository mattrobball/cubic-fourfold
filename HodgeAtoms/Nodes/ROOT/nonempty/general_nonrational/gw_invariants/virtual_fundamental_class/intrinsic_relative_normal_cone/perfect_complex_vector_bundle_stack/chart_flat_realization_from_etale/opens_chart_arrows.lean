module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules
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

/-- The opens of a scheme chart W and the images of their charts in the slice of the big flat site
over a point of W agree, compatibly with inclusions of opens. -/
theorem exists_opensChart_arrows (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩) :
    let X := sliceExtension F
    let q : SchemeCharts(X) ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    let Z : SchemeCharts(X) := schemeChart wW hwW
    let Y₀ : F.CoGrothendieck := ⟨Over.mk cW, yW⟩
    let Y : AsSmall.{1} F.CoGrothendieck := AsSmall.up.obj Y₀
    ∀ (γ : (schemeChartToBigFlat F).obj Z ⟶ Y₀)
      (h : ∀ B : SchemeCharts(X), (totalProj F).obj ((schemeChartToBigFlat F).obj B) = B.U)
      (_ : ∀ U : W.Opens, (totalProj F).map ((schemeChartToBigFlat F).map
        (opensChartsArrow hDM wW hwW U) ≫ γ) = eqToHom (h ((opensCharts hDM wW hwW).obj U)) ≫ U.ι)
      (_ : ∀ {U V : W.Opens} (i : U ⟶ V),
        (totalProj F).map ((schemeChartToBigFlat F).map ((opensCharts hDM wW hwW).map i)) =
          eqToHom (h ((opensCharts hDM wW hwW).obj U)) ≫ W.homOfLE i.le ≫
            eqToHom (h ((opensCharts hDM wW hwW).obj V)).symm),
      let Q' := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
        Pseudofunctor.CoGrothendieck.forget F
      let pY : Over Y ⥤ Over W := Over.post Q' ⋙ Over.iteratedSliceForward (Q'.obj Y)
      let B' : ∀ _ : W.Opens, Over Y := fun U => (Over.map (AsSmall.up.map γ : q.obj Z ⟶ Y)).obj
        (Over.mk (q.map (opensChartsArrow hDM wW hwW U)))
      ∃ ε : ∀ U : W.Opens, Over.mk U.ι ≅ pY.obj (B' U),
        (∀ U : W.Opens, (ε U).hom.left =
          eqToHom (h ((opensCharts hDM wW hwW).obj U)).symm) ∧
        ∀ {U V : W.Opens} (i : U ⟶ V)
          (kq : Over.mk (q.map (opensChartsArrow hDM wW hwW U)) ⟶
            Over.mk (q.map (opensChartsArrow hDM wW hwW V)))
          (_ : kq.left = q.map ((opensCharts hDM wW hwW).map i)),
          (Over.homMk (W.homOfLE i.le) (by simp) : Over.mk U.ι ⟶ Over.mk V.ι) ≫ (ε V).hom =
            (ε U).hom ≫ pY.map ((Over.map (AsSmall.up.map γ : q.obj Z ⟶ Y)).map kq) := by
  intro X q Z Y₀ Y γ h hι hres Q' pY B'
  refine ⟨fun U => Over.isoMk (eqToIso (h ((opensCharts hDM wW hwW).obj U)).symm) ?_,
    fun U => rfl, ?_⟩
  · refine (congrArg (fun t => eqToHom (h ((opensCharts hDM wW hwW).obj U)).symm ≫ t)
      (hι U)).trans ?_
    exact (eqToHom_trans_assoc (h ((opensCharts hDM wW hwW).obj U)).symm
      (h ((opensCharts hDM wW hwW).obj U)) U.ι).trans (Category.id_comp U.ι)
  · intro U V i kq hkq
    apply Over.OverMorphism.ext
    have h2 : (totalProj F).map (AsSmall.down.map kq.left) = _ :=
      (congrArg (fun t => (totalProj F).map (AsSmall.down.map t)) hkq).trans (hres i)
    refine Eq.trans ?_ (congrArg (fun t =>
      eqToHom (h ((opensCharts hDM wW hwW).obj U)).symm ≫ t) h2).symm
    exact ((eqToHom_trans_assoc (h ((opensCharts hDM wW hwW).obj U)).symm
      (h ((opensCharts hDM wW hwW).obj U)) _).trans (Category.id_comp _)).symm

end HodgeAtoms.Stack
