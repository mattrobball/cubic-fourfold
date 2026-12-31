module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ring_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

theorem coneSpecialization_topRing {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (W : RelativeConeEmbeddingChart p) :
  let Z := normalSheafChartEtaleObject W
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let trivialChart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let O₁ := (zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U
    trivialChart.v trivialChart.isEtale).obj ⊤
  let f₁ := ((sliceChartFunctor hX Z.object).obj O₁).hom
  let pt : (sectionPairPresheaf W.toSource Z.object hX hU).obj (op O₁) :=
    ⟨EtaleSiteHom.φ f₁, (EtaleSiteHom.iso f₁).symm⟩
  let rf := inducedEtaleRingedToposMorphism W.toSource hX hU
  ∀ z : Γ(W.U, ⊤),
    cotangentPulledBackRingSections rf.geometric rf.structureMap
      (dmSectionPairPoint W.toSource hX hU pt) (dmChartFunction Z z) =
      ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism W.U)).hom.app
        (op (AsSmall.equiv.functor.obj ⊤))).hom (ULift.up z) := by
  intro Z hU trivialChart O₁ f₁ pt rf z
  let Y : SchemeChartEtaleObjectData (schemeStack W.U).toSchPseudofunctor :=
    ⟨O₁,(⊤ : W.U.Opens).toScheme,Iso.refl _⟩
  have hm : relativeChartMap W.toSource hU hX Y Z pt = (⊤ : W.U.Opens).ι := by
    apply yoneda.map_injective
    erw [relativeChartMap_yonedaMap]
    change 𝟙 _ ≫ (sliceMap (V := AlgSpace.ofScheme.obj W.U) O₁).hom ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
    ext Q w
    change HodgeAtoms.Stack.pt (AlgSpace.ofScheme.obj W.U).obj
      ((O₁.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk w))) =
      (show Q.unop ⟶ (W.U.restrictFunctor ⋙ Over.forget W.U).obj ⊤ from w) ≫ (⊤ : W.U.Opens).ι
    have hh := schemeEtaleComparisonFunctor_obj_v_app_obj W.U (Scheme.Etale.mk (𝟙 W.U)) Q
      ((show Q.unop ⟶ (W.U.restrictFunctor ⋙ Over.forget W.U).obj ⊤ from w) ≫ (⊤ : W.U.Opens).ι)
    exact congrArg (fun x => HodgeAtoms.Stack.pt (yoneda.obj W.U) x)
      (hh.trans (congrArg (fun a : Q.unop ⟶ W.U => ULift.up.{1} (Discrete.mk a))
        (Category.comp_id _)))
  have htop : W.U.restrictFunctorΓ.inv.app (op ⊤) z = (⊤ : W.U.Opens).ι.appTop z := by
    rw [Scheme.restrictFunctorΓ_inv_app]
    simp only [Scheme.Hom.appTop]
    exact congrArg (fun f => W.U.presheaf.map f z) (Subsingleton.elim _ _)
  refine ((ringedInverseImage_sections_locally_pulledBack rf.geometric
    (structureSheafCommRing X.toSchPseudofunctor)).2 rf.structureMap _ _).trans ?_
  refine (dmStructureMap_chartFunction W.toSource hX hU Y Z pt z).trans ?_
  have hr := etaleZariskiStructureMapOnOpens W.U ⊤ z
  rw [htop] at hr
  rw [hm,dmChartFunction_def, Sheaf.moduleDirectImageRingMap_def]
  exact (congrArg ((toSheafify (etaleTopology (schemeStack W.U).toSchPseudofunctor)
    (structurePresheaf (schemeStack W.U).toSchPseudofunctor)).app (op O₁))
    (globalFunctionsMap_id_apply ((representedGlobalSectionsEvaluation (⊤ : W.U.Opens).toScheme).symm ((⊤ : W.U.Opens).ι.appTop z)))).trans hr.symm
end HodgeAtoms.Stack
