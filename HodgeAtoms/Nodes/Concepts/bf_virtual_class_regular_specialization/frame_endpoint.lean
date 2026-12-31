module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_homotopy
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transport_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.slice_representative.transitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.cochain_double_choose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.derived_pullback.api
import TauCeti.Algebra.Homology.DerivedCategory.Equivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison_public.normalChartConormalComparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.end_comparison
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.slice_representative.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

open CategoryTheory.Pretriangulated

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameHomotopy {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let OU := ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)
    let EU := SheafOfModules.{1} OU
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let L := A.cotangentObject hX hS
    let RU := structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor
    let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism chart.toSource hX hU
    let pull : SheafOfModules.{1} (ringCatSheaf R) ⥤ EU := Sheaf.modulePullback R RU η
    let D : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)) ⥤ DerivedCategory.{1} EU :=
      dmStackDerivedPullback chart.toSource hX hU
    letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
      ∀ (M : EU) (modelM : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
            schemeEtaleZariskiModulePresheaf chart.U M)
        (I' : RelativeDmCotangentPresentation (schemeStackMap chart.i))
        (closed' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I'.cotangentObject hU hP.isAlgebraicStack) ≅
          ((DerivedCategory.singleFunctor EU 0).obj M)⟦(1 : ℤ)⟧),
        isChartConormalEnd chart.i I' M modelM closed' →
      ∀ (N : EU) (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
            schemeEtaleZariskiModulePresheaf chart.U N)
        (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
        (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
          ((DerivedCategory.singleFunctor EU 0).obj N)⟦(1 : ℤ)⟧),
        isChartConormalEnd chart.i I N r closed →
        ∀ {Y Y₀ : SheafOfModules.{1} (ringCatSheaf R)} (r₀ : Y ⟶ Y₀)
          (ψ : DerivedCategory.Q.obj (double r₀ Stacks.ComplexShape.upIntRelNegOneZero) ⟶ L)
          (γ : pull.obj Y ⟶ N)
          (δ : D.obj L ⟶ I.cotangentObject hU hP.isAlgebraicStack)
          (_ : δ = (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap chart.i)
            chart.toSource chart.toTarget chart.overTarget.symm A I).val),
          RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
            (double r₀ Stacks.ComplexShape.upIntRelNegOneZero) N
            (D.map ψ ≫ δ ≫ conormalTruncationMap closed)
            (pull.map (doubleXIso₀ r₀ Stacks.ComplexShape.upIntRelNegOneZero).hom ≫ γ) →

          ∀ (γ' : pull.obj Y ⟶ M),
          RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
            (double r₀ Stacks.ComplexShape.upIntRelNegOneZero) M
            (D.map ψ ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap chart.i)
              chart.toSource chart.toTarget chart.overTarget.symm A I').val ≫ conormalTruncationMap closed')
            (pull.map (doubleXIso₀ r₀ Stacks.ComplexShape.upIntRelNegOneZero).hom ≫ γ') →
          ∃ (b : N ≅ M),
            (∀ (W : chart.U.Opens) (s : ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val.obj (op W)),
              ((Sheaf.moduleDirectImage (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism chart.U)).map
                b.hom).val.app (op (AsSmall.equiv.functor.obj W))
                  (r.hom.app (op W) (ULift.up s)) = modelM.hom.app (op W) (ULift.up s)) ∧
            ∃ k : pull.obj Y₀ ⟶ M, γ' - γ ≫ b.hom = pull.map r₀ ≫ k := by
  intro R OU EU hU hP L RU η pull D M modelM I' closed' hclosed N r I closed hI Y Y₀ r₀ ψ γ δ hδ hγ γ' hγ'
  obtain ⟨b, hb, hv⟩ := isChartConormalEnd.compare chart.i I I' N M r modelM closed closed' hI hclosed
  have hc := dmCotangentComparisonChangeTarget (f' := schemeStackMap chart.i) hX hU hS hP.isAlgebraicStack
    chart.toSource chart.toTarget chart.overTarget.symm A I I'
  let _ : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  have hg := hγ.comp_map b.hom
  rw [hδ, Category.assoc, Category.assoc, ← hb, ← Category.assoc _ _ (conormalTruncationMap closed'), hc] at hg

  obtain ⟨lim, colim, _⟩ := etaleModulePullback_exact_and_kInjective chart.toSource hX hU chart.etale
  have hi := exactPullbackCochainComparison_isIso R RU η
  refine ⟨b, hv, ?_⟩
  exact RepresentsInDegree.difference r₀ (D := D) (F := pull)
    (α := Sheaf.ringedToposPullbackCochainComparison R RU η) (by infer_instance)
    γ' (γ ≫ b.hom) hγ' (by simpa only [Category.assoc] using hg)

end HodgeAtoms.Stack
