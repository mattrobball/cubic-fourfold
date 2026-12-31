module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Mathlib.Topology.Category.TopPair
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.CategoryTheory.Iso
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
public section

open AlgebraicTopology.Singular TauCeti CategoryTheory

namespace HodgeAtoms

@[blueprint "projective_fundamental_class_comparison_complex_real_orientation_transport"]
theorem projectiveFundamentalClassComparisonComplexRealOrientationTransport
    (p : ℕ) (hp : 0 < p) :
    let E := EuclideanSpace ℂ (Fin p)
    let F := EuclideanSpace ℝ (Fin (2 * p))
    let I := complexEuclideanRealLinearIsometryEquiv p
    let hdimE : Module.finrank ℝ E = (2 * p - 1) + 1 := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
      omega
    let hdimF : Module.finrank ℝ F = (2 * p - 1) + 1 := by
      rw [finrank_euclideanSpace_fin]
      omega
    let oE := Orientation.reindex ℝ E (finCongr (show
        2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin p)) = (2 * p - 1) + 1 by
        rw [finrank_euclideanSpace_fin]
        omega))
      (complexOrientation E)
    let oF := Orientation.reindex ℝ F (finCongr (show
        2 * p = (2 * p - 1) + 1 by
        omega))
      ((EuclideanSpace.basisFun (Fin (2 * p)) ℝ).toBasis.orientation)
    let pairIso : pointComplementPair (0 : E) ≅ pointComplementPair (0 : F) :=
      TopPair.isoOfSubset I.toHomeomorph (fun _ => not_congr I.map_eq_zero_iff)
    relativeHomologyMap ℤ ((2 * p - 1) + 1) pairIso.hom
      ((relativeHomologyULiftIntegralIso (pointComplementPair (0 : E)) ((2 * p - 1) + 1)).hom
        ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
          (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : E))
          (n := 2 * p - 1) oE hdimE).val) =
    ((relativeHomologyULiftIntegralIso (pointComplementPair (0 : F)) ((2 * p - 1) + 1)).hom
      ((OpenPartialHomeomorph.refl F).localOrientationOfOrientedChart
        (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : F))
        (n := 2 * p - 1) oF hdimF).val) := by
  intro E F I hdimE hdimF oE oF pairIso
  let d := (2 * p - 1) + 1
  let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
  -- Step 1: Naturality of `relativeHomologyULiftIntegralIso` along `pairIso.hom`.
  have hnat :
      (relativeHomologyULiftIntegralIso (pointComplementPair (0 : E)) d).hom ≫
        (relativeHomologyFunctor ℤ d).map pairIso.hom =
      TopPair.singularHomologyMap pairIso.hom Z d ≫
        (relativeHomologyULiftIntegralIso (pointComplementPair (0 : F)) d).hom := by
    have hTC := relativeHomologyTauCetiIso_naturality ℤ pairIso.hom d
    have hTC' :
        (relativeHomologyTauCetiIso ℤ (pointComplementPair (0 : E)) d).inv ≫
          (relativeHomologyFunctor ℤ d).map pairIso.hom =
        TopPair.singularHomologyMap pairIso.hom (ModuleCat.of ℤ ℤ) d ≫
          (relativeHomologyTauCetiIso ℤ (pointComplementPair (0 : F)) d).inv := by
      rw [← cancel_epi (relativeHomologyTauCetiIso ℤ (pointComplementPair (0 : E)) d).hom,
        Iso.hom_inv_id_assoc, ← Category.assoc, ← hTC, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have hcoeff :
        ((HomologicalComplex.homologyFunctor _ _ d).mapIso
            (eqToIso (TopPair.singularChainComplexFunctor_obj_obj (pointComplementPair (0 : E)) Z).symm ≪≫
              ((TopPair.singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso
                (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (pointComplementPair (0 : E)) ≪≫
              eqToIso (TopPair.singularChainComplexFunctor_obj_obj (pointComplementPair (0 : E)) (ModuleCat.of ℤ ℤ)))).hom ≫
          TopPair.singularHomologyMap pairIso.hom (ModuleCat.of ℤ ℤ) d =
        TopPair.singularHomologyMap pairIso.hom Z d ≫
          ((HomologicalComplex.homologyFunctor _ _ d).mapIso
            (eqToIso (TopPair.singularChainComplexFunctor_obj_obj (pointComplementPair (0 : F)) Z).symm ≪≫
              ((TopPair.singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso
                (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (pointComplementPair (0 : F)) ≪≫
              eqToIso (TopPair.singularChainComplexFunctor_obj_obj (pointComplementPair (0 : F)) (ModuleCat.of ℤ ℤ)))).hom := by
      change HomologicalComplex.homologyMap _ d ≫ HomologicalComplex.homologyMap _ d =
        HomologicalComplex.homologyMap _ d ≫ HomologicalComplex.homologyMap _ d
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      congr 1
      simp
    simp only [relativeHomologyULiftIntegralIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hTC', ← Category.assoc, hcoeff, Category.assoc]
  -- Step 2: `I` carries `oE` to `oF`.
  have ho : Orientation.map (Fin d) I.toLinearEquiv oE = oF := by
    dsimp only [oE, oF]
    rw [Orientation.map_reindex, map_complexEuclideanRealLinearIsometryEquiv_complexOrientation p,
      ← Module.Basis.orientation_reindex, ← Module.Basis.orientation_reindex,
      ← Module.Basis.orientation_reindex]
    congr 1
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp [finCongr]
  -- Step 3: Naturality of `singularHomologyComplSingletonIsoOfOrientation` on identity charts.
  let eE := singularHomologyComplSingletonIsoOfOrientation Z (OpenPartialHomeomorph.refl E)
    (OpenPartialHomeomorph.mem_refl_source (0 : E)) oE hdimE
  let eF := singularHomologyComplSingletonIsoOfOrientation Z (OpenPartialHomeomorph.refl F)
    (OpenPartialHomeomorph.mem_refl_source (0 : F)) oF hdimF
  have hpairEq :
      pairIso.hom =
        TopPair.ofSubsetMap (X := TopCat.of E) (Y := TopCat.of F)
          (TopCat.ofHom ⟨I, I.continuous⟩) (B := {(0 : E)}ᶜ) (B' := {(0 : F)}ᶜ)
          (fun _ hy h => hy (I.injective (h.trans I.map_zero.symm))) := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext x
      refine Subtype.ext ?_
      change (TopPair.Hom.snd pairIso.hom x).1 = _
      erw [TopPair.ofSubsetMap_snd_apply]
      rfl
    · ext x
      change TopPair.Hom.fst pairIso.hom x = _
      erw [TopPair.ofSubsetMap_fst_apply]
      rfl
  have he : TopPair.singularHomologyMap pairIso.hom Z d ≫ eF.hom = eE.hom := by
    simp only [eE, eF, singularHomologyComplSingletonIsoOfOrientation_refl_hom]
    rw [← TopPair.reducedSingularHomologyδ_naturality_assoc]
    congr 1
    rw [hpairEq]
    erw [← Functor.map_comp_assoc,
      I.snd_ofSubsetMap_comp_complSingletonHomotopyEquivSphere 0 0 I.map_zero,
      Functor.map_comp_assoc]
    have hs := reducedSingularHomologySphereIsoOfOrientation_hom_naturality Z oE oF I ho hdimE
    have hdimF' : (LinearEquiv.finrank_eq I.toLinearEquiv).symm.trans hdimE = hdimF :=
      Subsingleton.elim _ _
    rw [hdimF'] at hs
    exact congrArg (fun g => (reducedSingularHomologyFunctor Z (2 * p - 1)).map
      (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun) ≫ g) hs
  have hTC_apply :
      TopPair.singularHomologyMap pairIso.hom Z d
        ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
          (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : E))
          (n := 2 * p - 1) oE hdimE).val =
      ((OpenPartialHomeomorph.refl F).localOrientationOfOrientedChart
        (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : F))
        (n := 2 * p - 1) oF hdimF).val := by
    rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
      OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
    apply (ConcreteCategory.bijective_of_isIso eF.hom).1
    rw [← ConcreteCategory.comp_apply, he]
    exact (eE.inv_hom_id_apply 1).trans (eF.inv_hom_id_apply 1).symm
  -- Combine Steps 1 and 3.
  change ((relativeHomologyULiftIntegralIso (pointComplementPair (0 : E)) d).hom ≫
    (relativeHomologyFunctor ℤ d).map pairIso.hom) _ = _
  rw [hnat, ConcreteCategory.comp_apply, hTC_apply]

end HodgeAtoms
