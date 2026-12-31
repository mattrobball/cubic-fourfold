module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.FundamentalClass
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeClass
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular TauCeti
open scoped Simplicial

namespace HodgeAtoms

/-- The faces of HodgeConjecture's standard affine `(n + 1)`-simplex of `ℝ^{n+1}` (ordered
vertices `e₀, …, e_n, (-1, …, -1)`) avoid the origin. -/
@[blueprint "projective_fundamental_class_comparison_real_model_normalization_standard_faces"]
theorem standardSingularSimplex_faces_avoid_origin (n : ℕ) (i : Fin (n + 2)) :
    Set.range ((puncturedPair ℝ (n + 1)).fst.toSSetObjEquiv _
        ((TopCat.toSSet.obj (puncturedPair ℝ (n + 1)).fst).δ i
          (standardSingularSimplex (n + 1)))) ⊆
      Set.range (puncturedPair ℝ (n + 1)).map := by
  rintro _ ⟨t, rfl⟩
  refine ⟨standardFaceMap n i t, ?_⟩
  change (standardFaceMap n i t).val = _
  rw [TopCat.toSSetObjEquiv_δ_apply]
  simp only [standardFaceMap, standardSingularSimplex]
  rfl

/-- Tau Ceti's relative class, with coefficients `ULift ℤ`, of HodgeConjecture's standard affine
`(n + 1)`-simplex of `ℝ^{n+1}` is carried by the comparison with HodgeConjecture's integral
relative homology to the standard real local class `standardLocalClass ℤ (n + 1)`. -/
@[blueprint "projective_fundamental_class_comparison_real_model_normalization_simplex_class_bridge"]
theorem relClass_standardSingularSimplex_eq_standardLocalClass (n : ℕ) :
    (relativeHomologyULiftIntegralIso (puncturedPair ℝ (n + 1)) (n + 1)).hom
        (((puncturedPair ℝ (n + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
          (standardSingularSimplex (n + 1))
          (standardSingularSimplex_faces_avoid_origin n)).hom (ULift.up 1)) =
      standardLocalClass ℤ (n + 1) := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let B : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let PR : TopPair.{0} := puncturedPair ℝ (n + 1)
  let eIso : Z ≅ B := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  have hσR := standardSingularSimplex_faces_avoid_origin n
  have htR : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj PR.fst).δ i (standardSingularSimplex (n + 1)) =
        (TopCat.toSSet.map PR.map).app _ (standardFaceSimplex n i) := by
    intro i
    apply (PR.fst.toSSetObjEquiv _).injective
    ext t
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_toSSet_map_app]
    simp only [standardSingularSimplex, standardFaceSimplex, standardFaceMap,
      ContinuousMap.comp_apply]
    rfl
  have hcoeff_hom : ∀ (Q : TopPair.{0}),
      (relativeHomologyULiftIntegralIso Q (n + 1)).hom =
        HomologicalComplex.homologyMap
            (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
              (TopPair.toSSetPair.obj Q)) (n + 1) ≫
          (relativeHomologyTauCetiIso ℤ Q (n + 1)).inv := by
    intro Q
    unfold relativeHomologyULiftIntegralIso
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    congr 1
    apply congrArg (HomologicalComplex.homologyMap · (n + 1))
    simp [eIso]
  apply (relativeHomologyTauCetiIso ℤ PR (n + 1)).toLinearEquiv.injective
  change (relativeHomologyTauCetiIso ℤ PR (n + 1)).hom _ =
    (relativeHomologyTauCetiIso ℤ PR (n + 1)).hom (standardLocalClass ℤ (n + 1))
  have hcoeff :
      (relativeHomologyTauCetiIso ℤ PR (n + 1)).hom
          ((relativeHomologyULiftIntegralIso PR (n + 1)).hom
            ((PR.relClass Z (standardSingularSimplex (n + 1)) hσR).hom (ULift.up 1))) =
        (PR.relClass B (standardSingularSimplex (n + 1)) hσR).hom 1 := by
    rw [hcoeff_hom PR]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [Iso.inv_hom_id_apply]
    let K := TopPair.toSSetPair.obj PR
    let φK := ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app K
    have hnat_mor :
        PR.relClass Z (standardSingularSimplex (n + 1)) hσR ≫
            HomologicalComplex.homologyMap φK (n + 1) =
          eIso.hom ≫ PR.relClass B (standardSingularSimplex (n + 1)) hσR := by
      rw [TopPair.relClass_eq PR Z _ hσR (standardFaceSimplex n) htR,
          TopPair.relClass_eq PR B _ hσR (standardFaceSimplex n) htR]
      erw [SSetPair.relClass_def, SSetPair.relClass_def]
      rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
        HomologicalComplex.liftCycles_comp_cyclesMap, ← Category.assoc,
        HomologicalComplex.comp_liftCycles]
      congr 2
      have hπ_nat : (K.chainComplexπ Z) ≫ φK =
          ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app K.right ≫
            (K.chainComplexπ B) := by
        have h := PR.singularChainComplexπ_coefficient_naturality eIso.hom
        rw [TauCeti.singularChainComplexFunctor_map_app] at h
        exact h.symm
      have hπ_f := congrArg (fun φ => φ.f (n + 1)) hπ_nat
      have hι_nat : K.right.ιChainComplex (R := Z) (standardSingularSimplex (n + 1)) ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app K.right).f (n + 1) =
          eIso.hom ≫ K.right.ιChainComplex (R := B) (standardSingularSimplex (n + 1)) :=
        SSet.ιChainComplex_chainComplexFunctor_map_app_f eIso.hom (standardSingularSimplex (n + 1))
      change (K.right.ιChainComplex (R := Z) (standardSingularSimplex (n + 1)) ≫
          (K.chainComplexπ Z).f (n + 1)) ≫ φK.f (n + 1) =
        eIso.hom ≫ K.right.ιChainComplex (R := B) (standardSingularSimplex (n + 1)) ≫
          (K.chainComplexπ B).f (n + 1)
      rw [Category.assoc, show (K.chainComplexπ Z).f (n + 1) ≫ φK.f (n + 1) =
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app K.right).f (n + 1) ≫
            (K.chainComplexπ B).f (n + 1) from hπ_f, ← Category.assoc, hι_nat, Category.assoc]
    exact ConcreteCategory.congr_hom hnat_mor (ULift.up 1)
  rw [hcoeff]
  have hrhs :
      standardLocalCycle ℤ (n + 1) ≫ (standardLocalRelativeChainComplex ℤ (n + 1)).homologyπ (n + 1) ≫
          (relativeHomologyTauCetiIso ℤ PR (n + 1)).hom =
        PR.relClass B (standardSingularSimplex (n + 1)) hσR := by
    rw [TopPair.relClass_eq PR B _ hσR (standardFaceSimplex n) htR]
    erw [SSetPair.relClass_def]
    let cocIso : (standardLocalRelativeChainComplex ℤ (n + 1)) ≅
        (TopPair.toSSetPair.obj PR).chainComplex B :=
      Limits.IsColimit.coconePointUniqueUpToIso
        (Limits.cokernelIsCokernel
          (SSet.chainComplexMap (TopPair.toSSetPair.obj PR).hom B))
        (PR.isColimitCokernelCoforkSingularChainComplex B)
    have hiso_eq : (relativeHomologyTauCetiIso ℤ PR (n + 1)).hom =
        HomologicalComplex.homologyMap cocIso.hom (n + 1) := rfl
    rw [hiso_eq, HomologicalComplex.homologyπ_naturality, ← Category.assoc]
    dsimp only [standardLocalCycle]
    rw [HomologicalComplex.liftCycles_comp_cyclesMap]
    congr 2
    · have hcoc : relativeChainProjection ℤ PR ≫ cocIso.hom =
          (TopPair.toSSetPair.obj PR).chainComplexπ B :=
        Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
          (Limits.cokernelIsCokernel
            (SSet.chainComplexMap (TopPair.toSSetPair.obj PR).hom B))
          (PR.isColimitCokernelCoforkSingularChainComplex B)
          Limits.WalkingParallelPair.one
      have hcoc_f := congrArg (fun φ => φ.f (n + 1)) hcoc
      dsimp only [standardLocalChain, standardLocalProjection]
      rw [Category.assoc]
      exact congrArg (standardAmbientSimplexChain ℤ (n + 1) ≫ ·) hcoc_f
    · simp
  exact (ConcreteCategory.congr_hom hrhs 1).symm

end HodgeAtoms
