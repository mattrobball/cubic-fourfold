module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.complex_model_normalization
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.chart_orientation_transport
import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison.ulift_int_homology_iso_eq_map_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import Mathlib.Algebra.Homology.Monoidal

@[expose] public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory TauCeti
open scoped ContDiff Manifold

attribute [local instance] ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

private theorem sourceProjectionCoefficientCompatibility (P : TopPair.{0}) (n : ℕ) :
    (TauCeti.uliftIntHomologyIso P.fst n).hom ≫ relativeHomologyProjection ℤ P n =
      P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫
        (relativeHomologyULiftIntegralIso P n).hom := by
  rw [uliftIntHomologyIso_eq_mapIso]
  let c := relativeHomologyTauCetiIso ℤ P n
  let u := (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  let a : (TopCat.toSSet.obj P.fst).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≅
      Homology ℤ P.fst n :=
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso u).app P.fst
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let S := ModuleCat.of ℤ ℤ
  let F := TopPair.singularChainComplexFunctor (ModuleCat.{0} ℤ)
  let eR : (F.obj R).obj P ≅ P.singularChainComplex R :=
    eqToIso (TopPair.singularChainComplexFunctor_obj_obj P R)
  let eS : (F.obj S).obj P ≅ P.singularChainComplex S :=
    eqToIso (TopPair.singularChainComplexFunctor_obj_obj P S)
  let d : P.singularChainComplex R ≅ P.singularChainComplex S :=
    eR.symm ≪≫ (F.mapIso u).app P ≪≫ eS
  let J : P.singularHomology R n ≅ P.singularHomology S n :=
    (HomologicalComplex.homologyFunctor _ _ n).mapIso d
  have hJ : (relativeHomologyULiftIntegralIso P n).hom = J.hom ≫ c.inv := rfl
  let v : P.singularChainComplex R ⟶ P.singularChainComplex S :=
    ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map u.hom).app
      (TopPair.toSSetPair.obj P)
  have hv : (F.map u.hom).app P = eR.hom ≫ v ≫ eS.inv :=
    TopPair.singularChainComplexFunctor_map_app P u.hom
  have hd : d.hom = v := by
    change eR.inv ≫ (F.map u.hom).app P ≫ eS.hom = v
    rw [hv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hπ : a.hom ≫ P.singularHomologyπ S n = P.singularHomologyπ R n ≫ J.hom := by
    have h := (TopPair.singularChainComplexπ_coefficient_naturality P u.hom).trans
      (congrArg (fun g => P.singularChainComplexπ R ≫ g) hd.symm)
    have hh := congrArg (fun g => HomologicalComplex.homologyMap g n) h
    exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      (hh.trans (HomologicalComplex.homologyMap_comp _ _ n))
  have hproj : relativeHomologyProjection ℤ P n ≫ c.hom = P.singularHomologyπ S n :=
    relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℤ P n
  have hstart : (a.hom ≫ relativeHomologyProjection ℤ P n) ≫ c.hom =
      a.hom ≫ P.singularHomologyπ S n :=
    (Category.assoc a.hom _ _).trans
      (congrArg (fun (g : Homology ℤ P.fst n ⟶ P.singularHomology S n) => a.hom ≫ g) hproj)
  have hcomp : (relativeHomologyULiftIntegralIso P n).hom ≫ c.hom = J.hom := by
    rw [hJ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hend : (P.singularHomologyπ R n ≫ (relativeHomologyULiftIntegralIso P n).hom)
      ≫ c.hom = P.singularHomologyπ R n ≫ J.hom :=
    (Category.assoc _ _ _).trans (congrArg (fun g => P.singularHomologyπ R n ≫ g) hcomp)
  exact (cancel_mono c.hom).mp (hstart.trans (hπ.trans hend.symm))

/-- The Tau Ceti fundamental class of the complex orientation of projective `5`-space has, in
every holomorphic chart, the NEGATIVE of the chart local class as its local image (Tau Ceti's
local-orientation convention differs from the standard complex local class by `(-1)^5`). -/
@[blueprint "projective_fundamental_class_comparison_local_images_source"]
theorem projectiveFundamentalClassComparisonSourceLocalImages :
    letI : ChartedSpace (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ)) :=
      Projectivization.instChartedSpace
    letI : T2Space (Projectivization ℂ (Fin 6 → ℂ)) :=
      Projectivization.instT2Space
    ∀ (y : Projectivization ℂ (Fin 6 → ℂ))
      (ψ : OpenPartialHomeomorph (Projectivization ℂ (Fin 6 → ℂ)) (Fin 5 → ℂ)),
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω
        (Projectivization ℂ (Fin 6 → ℂ)) → ∀ hy : y ∈ ψ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) 10).hom
          ((TauCeti.uliftIntHomologyIso
            (TopCat.of (Projectivization ℂ (Fin 6 → ℂ))) 10).hom
            (projectiveComplexFundamentalClass 5)) = -chartLocalClass 5 ψ y hy := by
  let : ChartedSpace (Fin 5 → ℂ) (Projectivization ℂ (Fin 6 → ℂ)) :=
    Projectivization.instChartedSpace
  let : T2Space (Projectivization ℂ (Fin 6 → ℂ)) :=
    Projectivization.instT2Space
  let : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω (Projectivization ℂ (Fin 6 → ℂ)) :=
    Projectivization.instIsManifold ω
  intro y ψ hψ hy
  have hatlas :
      chartAt (Fin 5 → ℂ) y ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω
          (Projectivization ℂ (Fin 6 → ℂ)) :=
    IsManifold.chart_mem_maximalAtlas y
  have hindep :
      chartLocalClass 5 ψ y hy =
        chartLocalClass 5 (chartAt (Fin 5 → ℂ) y) y
          (mem_chart_source (Fin 5 → ℂ) y) :=
    chartLocalClass_eq 5 ψ (chartAt (Fin 5 → ℂ) y) hψ hatlas y hy
      (mem_chart_source (Fin 5 → ℂ) y)
  rw [hindep]
  -- The projective class is the fundamental class of the complex orientation on the
  -- Euclidean model of the standard affine charts.
  have hfund :
      (relativeHomologyProjection ℤ (pointComplementPair y) 10).hom
          ((TauCeti.uliftIntHomologyIso
            (TopCat.of (Projectivization ℂ (Fin 6 → ℂ))) 10).hom
            (projectiveComplexFundamentalClass 5)) =
        -chartLocalClass 5 (chartAt (Fin 5 → ℂ) y) y
          (mem_chart_source (Fin 5 → ℂ) y) := by
    let Φ := (EuclideanSpace.equiv (Fin (4 + 1)) ℂ).symm.toDiffeomorph
    let : ChartedSpace (EuclideanSpace ℂ (Fin (4 + 1)))
        (Projectivization ℂ (Fin ((4 + 1) + 1) → ℂ)) :=
      Φ.toHomeomorph.chartedSpaceComp
        (Projectivization ℂ (Fin ((4 + 1) + 1) → ℂ))
    let hComplex : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (4 + 1))) 1
        (Projectivization ℂ (Fin ((4 + 1) + 1) → ℂ)) :=
      (Φ.isManifold_chartedSpaceComp
        (Projectivization ℂ (Fin ((4 + 1) + 1) → ℂ))).of_le (by simp)
    let : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin (4 + 1))) :=
      InnerProductSpace.complexToReal
    let : IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin (4 + 1))) 1
        (Projectivization ℂ (Fin ((4 + 1) + 1) → ℂ)) :=
      hComplex.restrictScalars ℝ
    let o := complexManifoldOrientation (EuclideanSpace ℂ (Fin (4 + 1)))
      (Projectivization ℂ (Fin ((4 + 1) + 1) → ℂ))
    let hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin (4 + 1))) = (2 * 4 + 1) + 1 := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    let o' := o.reindex (finCongr (by
      rw [finrank_euclideanSpace_fin] :
        2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin (4 + 1))) = (2 * 4 + 1) + 1))
    have hpc : projectiveComplexFundamentalClass 5 =
        (o'.toHomologicalOrientation hdim).fundamentalClass hdim := by
      unfold projectiveComplexFundamentalClass
      rfl
    rw [hpc]
    set oH := o'.toHomologicalOrientation hdim
    have hloc := oH.singularHomologyToLocalHomology_fundamentalClass hdim y
    have hπ := singularHomologyToLocalHomology_eq_singularHomologyπ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) y (oH.fundamentalClass hdim)
    have hchartOrient : oH y =
        (chartAt (EuclideanSpace ℂ (Fin (4 + 1))) y).localOrientationOfOrientedChart
          (mem_chart_source _ y) (o'.orientationAt y) hdim := by
      rw [Manifold.Orientation.toHomologicalOrientation_apply,
        localOrientationOfManifoldOrientation_eq]
    -- Coefficient change commutes with projection to the complement of a point.
    let P := pointComplementPair y
    let n : ℕ := 10
    have hsq : (TauCeti.uliftIntHomologyIso P.fst n).hom ≫ relativeHomologyProjection ℤ P n =
        P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫
          (relativeHomologyULiftIntegralIso P n).hom :=
      sourceProjectionCoefficientCompatibility P n
    have hbridge :
        (relativeHomologyProjection ℤ P n).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 6 → ℂ))) n).hom
              (oH.fundamentalClass hdim)) =
          (relativeHomologyULiftIntegralIso P n).hom ((oH y).val) := by
      have hπ' : ((oH y).val) =
          (P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom
            (oH.fundamentalClass hdim) := by
        rw [← hloc, hπ]
      rw [hπ']
      exact ConcreteCategory.congr_hom hsq (oH.fundamentalClass hdim)
    rw [hbridge, hchartOrient]
    -- The oriented-chart generator of the complex orientation is minus the chart local class.
    exact projectiveFundamentalClassComparisonChartOrientationTransport
      projectiveFundamentalClassComparisonComplexModelNormalization y
  exact hfund

end HodgeAtoms
