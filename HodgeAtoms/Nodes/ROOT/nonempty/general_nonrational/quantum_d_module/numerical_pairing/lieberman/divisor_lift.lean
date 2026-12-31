module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.integral_rational_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import TauCeti.Algebra.Homology.Bifunctor.Basic

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped Manifold ContDiff TauCeti.ComplexManifold

set_option maxRecDepth 4096

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- Comparison of the rational field-to-de Rham map with the singular-to-de Rham comparison
after extending coefficients from `ℚ` to `ℂ`. -/
theorem rationalCohomology_to_deRham_comparison
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom] [Smooth X.hom]
    [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (n : ℕ)
    (x : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) :
    AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X n
        (((AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology
          X n).trans
          (cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) n).toLinearEquiv).symm x) =
      singularToDeRhamComparison X n
        (rationalToComplexCohomology (TopCat.of (ComplexPoint X)) n x) := by
  let T := TopCat.of (ComplexPoint X)
  letI : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} T) := inferInstance
  letI : CompactSpace (ComplexPoint X) := inferInstance
  letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
    fun U => TopologicalSpace.opens_paracompactSpace_of_compact_chartedSpace
      (H := Fin N → ℂ) U
  let eCanon :=
    (AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X n).trans
      (cochainModelComparison ℚ T n).toLinearEquiv
  change AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X n
      (eCanon.symm x) = _
  let d := TopologicalSpace.dim X.left
  letI : SmoothOfRelativeDimension d X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars ℝ (inferInstance :
      IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
  let hfinite : ∀ m : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology m) := fun m =>
    finiteDimensional_singularHomology_of_compactManifold
      (𝓘(ℝ, Fin d → ℂ)) m (ComplexPoint X)
  let eULiftC :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
  let eBeta :=
    LinearEquiv.ofBijective
      (LinearMap.liftBaseChange ℂ
        (ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).1.2.1 n)))
      (by
        obtain ⟨e, he⟩ :=
          (finiteComparison_rationalToComplexCoefficients (ComplexPoint X) hfinite n).1
        have hcoe : (⇑(LinearMap.liftBaseChange ℂ
            (ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).1.2.1 n)))) = ⇑e := by
          funext t
          exact (LinearMap.congr_fun he t).symm
        rw [hcoe]
        exact e.bijective)
  let eULiftQ :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℚ T).1).toLinearEquiv
  let eHC :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℚ T)).toLinearEquiv
  let eSheaf :=
    (AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X n).symm
  let eTensor := ((eULiftQ.trans (eHC.trans eSheaf)).baseChange ℚ ℂ _ _)
  let eDeRham :=
    LinearEquiv.ofBijective
      (LinearMap.liftBaseChange ℂ
        (AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X n))
      (HodgeAtoms.TwistInvariance.betti_deRham_complexification_bijective X n)
  let betaTarget :=
    (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).obj
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T))
  have hBeta : eBeta.symm (eULiftC (rationalToComplexCohomology T n x)) =
      (1 : ℂ) ⊗ₜ[ℚ] eULiftQ.symm x := by
    apply eBeta.symm_apply_eq.mpr
    change (eULiftC (rationalToComplexCohomology T n x) : betaTarget) = _
    have hcoeff : eULiftC (rationalToComplexCohomology T n x) =
        ((rationalToComplexBettiCoefficients T).1.2.1 n).hom (eULiftQ.symm x) := by
      dsimp [rationalToComplexCohomology]
      change eULiftC (eULiftC.symm
        (((rationalToComplexBettiCoefficients T).1.2.1 n).hom (eULiftQ.symm x))) = _
      exact eULiftC.apply_symm_apply _
    rw [hcoeff]
    change ((rationalToComplexBettiCoefficients T).1.2.1 n).hom (eULiftQ.symm x) =
      (LinearMap.liftBaseChange ℂ
        (ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).1.2.1 n)))
        (1 ⊗ₜ[ℚ] eULiftQ.symm x)
    exact (LinearMap.liftBaseChange_one_tmul (A := ℂ)
      (ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).1.2.1 n))
      (eULiftQ.symm x)).symm
  have hTensor : eTensor ((1 : ℂ) ⊗ₜ[ℚ] eULiftQ.symm x) =
      (1 : ℂ) ⊗ₜ[ℚ] eCanon.symm x := by
    dsimp only [eTensor]
    rw [LinearEquiv.baseChange_tmul]
    simp only [LinearEquiv.trans_apply]
    rw [eULiftQ.apply_symm_apply]
    rfl
  rw [singularToDeRhamComparison_eq X n]
  change AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X n
      (eCanon.symm x) =
    eDeRham (eTensor (eBeta.symm (eULiftC (rationalToComplexCohomology T n x))))
  rw [hBeta, hTensor]
  simp [eDeRham, LinearMap.liftBaseChange_one_tmul]

private theorem rationalToComplex_mem_componentMap
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (S : Submodule ℂ V) (z : V) (hz : z ∈ S) :
    f z ∈ Submodule.map f S := by
  exact ⟨z, hz, rfl⟩

/-- The rational singular-cohomology consequence of Lefschetz `(1,1)` for a smooth projective
complex variety. A degree-two rational class of de Rham type `(1,1)` has a positive multiple
equal to the rational image of the first Chern class of an algebraic invertible sheaf.
See Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Theorems 7.2, 7.10, and 8.30. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.divisor_lift"]
theorem liebermanDivisorLift
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let T := TopCat.of (ComplexPoint X)
    let C := T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let V11 : Submodule ℂ C := (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 1 1
    ∀ x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2,
      rationalToComplexCohomology T 2 x ∈ V11 →
      ∃ m : ℕ, 0 < m ∧ ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left,
        (m : ℚ) • x = (integralCoefficientMap T 2).hom
          ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X N L)) := by
  intro T C V11 x hx
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
  letI : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) := inferInstance
  let hY : «def.projective_variety» X.left X.hom := ⟨inferInstance, inferInstance⟩
  letI : CompactSpace (ComplexPoint X) := inferInstance
  letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
    fun U => TopologicalSpace.opens_paracompactSpace_of_compact_chartedSpace
      (H := Fin N → ℂ) U
  let coefficientComparison := rationalSheafSingularCoefficientCompatibility X N 2
  let eQ := Classical.choose coefficientComparison
  let h := eQ.symm x
  let eCanon :=
    (AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X 2).trans
      (cochainModelComparison ℚ T 2).toLinearEquiv
  have hCanon : ∀ z : AlgebraicTopology.Singular.Cohomology ℤ T 2,
      eCanon ((CategoryTheory.Sheaf.H.map
        ((TopCat.Sheaf.constantFunctor T).map
          (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) 2
        (Abelian.Ext.chgUniv (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology
          N (ComplexPoint X) 2 z)))) =
        (integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom z) := by
    intro z
    change (cochainModelComparison ℚ T 2).hom
      (AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X 2
        ((CategoryTheory.Sheaf.H.map
          ((TopCat.Sheaf.constantFunctor T).map
            (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) 2
          (Abelian.Ext.chgUniv (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology
            N (ComplexPoint X) 2 z))))) = _
    rw [integralRationalSheafComparisonNaturality X N 2 z,
      HodgeAtoms.integralRationalModelComparison]
  have heCanon : eCanon = eQ := (Classical.choose_spec coefficientComparison).2 eCanon hCanon
  have hcmp : AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X 2 h =
      singularToDeRhamComparison X 2 (rationalToComplexCohomology T 2 x) := by
    dsimp only [h]
    rw [← heCanon]
    exact rationalCohomology_to_deRham_comparison X N 2 x
  have hfilter : singularToDeRhamComparison X 2 (rationalToComplexCohomology T 2 x) ∈
      AlgebraicGeometry.ComplexPoint.hodgeFiltrationComplexSubmodule X 1 2 := by
    change rationalToComplexCohomology T 2 x ∈
      (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 1 1 at hx
    have hmapped := rationalToComplex_mem_componentMap
      (singularToDeRhamComparison X 2).toLinearMap
      ((deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 1 1)
      (rationalToComplexCohomology T 2 x) hx
    simpa using HodgeAtoms.smoothType_maps_to_hodgeFiltration X N 1 1 hmapped
  have h11 : h ∈ AlgebraicGeometry.ComplexPoint.hodgeClasses ℚ X 1 := by
    rw [AlgebraicGeometry.ComplexPoint.hodgeClasses_rat_eq_comap_hodgeFiltrationComplexSubmodule]
    change AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X 2 h ∈
      AlgebraicGeometry.ComplexPoint.hodgeFiltrationComplexSubmodule X 1 2
    rw [hcmp]
    exact hfilter
  obtain ⟨m, hm, D, hD⟩ := lefschetz11DivisorLift X N hY h h11
  refine ⟨m, hm, D.toInvertibleSheaf, ?_⟩
  have hD' : eQ.symm ((integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom
        (algebraicLineBundleFirstChernClass X N D.toInvertibleSheaf))) = (m : ℚ) • h := hD
  have hmul : eQ ((m : ℚ) • h) = (integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom
        (algebraicLineBundleFirstChernClass X N D.toInvertibleSheaf)) := by
    rw [← eQ.apply_symm_apply ((integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom
        (algebraicLineBundleFirstChernClass X N D.toInvertibleSheaf)))]
    exact congrArg eQ hD'.symm
  rw [← hmul]
  simp [h]

end HodgeAtoms
