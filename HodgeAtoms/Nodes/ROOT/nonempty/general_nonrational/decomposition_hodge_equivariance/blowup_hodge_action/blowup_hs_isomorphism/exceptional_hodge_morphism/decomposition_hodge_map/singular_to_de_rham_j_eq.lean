module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

/-- The scalar extension of the rational-to-complex coefficient map in each degree
is bijective for a smooth projective complex variety. -/
@[blueprint "bijective_liftBaseChange_rationalToComplex"]
theorem bijective_liftBaseChange_rationalToComplexBettiCoefficients
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (m : ℕ) :
    Function.Bijective
      (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom.liftBaseChange ℂ) := by
  let dD : ℕ := TopologicalSpace.dim Y.left
  letI : SmoothOfRelativeDimension dD Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.left) Y.hom)
  letI : IsManifold 𝓘(ℝ, Fin dD → ℂ) ∞ (ComplexPoint Y) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin dD → ℂ) ∞ (ComplexPoint Y))
  have hfinite : ∀ mm : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (ComplexPoint Y))).homology mm) := fun mm =>
    finiteDimensional_singularHomology_of_compactManifold (𝓘(ℝ, Fin dD → ℂ)) mm (ComplexPoint Y)
  obtain ⟨e, he⟩ := (finiteComparison_rationalToComplexCoefficients (ComplexPoint Y) hfinite m).1
  have hcoe : (⇑(((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom.liftBaseChange ℂ)) = ⇑e := by
    funext t
    exact (LinearMap.congr_fun he t).symm
  rw [hcoe]
  exact e.bijective

/-- The singular-to-de Rham comparison sends the coefficient-change image of a
rational class to its image under the degreewise Betti-to-de Rham comparison. -/
@[blueprint "singular_to_de_rham_j_eq"]
theorem singularToDeRhamComparison_j_eq
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (m : ℕ)
    (x : (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m) :
    let T : TopCat := TopCat.of (ComplexPoint Y)
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let HQ : ℕ → ModuleCat ℚ := fun n => T.singularCohomology BQ ℚ BQ n
    let HC : ℕ → ModuleCat ℂ := fun n => T.singularCohomology BC ℂ BC n
    let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let j : ∀ n : ℕ, HQ n ⟶ RQ.obj (HC n) := fun n =>
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
          RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
            n).mapIso (singularCochainULiftIso ℂ T).1).hom
    let compD : HQ m ≃ₗ[ℚ] Cohomology ℚ T m :=
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv
    letI : ∀ U : Opens (ComplexPoint Y), ParacompactSpace U := fun U => openParacompactSpace Y U
    singularToDeRhamComparison Y m ((j m).hom x) =
      ((fieldToDeRhamCohomologyLinear ℚ Y m).comp
        (rationalCohomologyLinearEquivSingularCohomology Y m).symm.toLinearMap).liftBaseChange ℂ
          (1 ⊗ₜ[ℚ] (compD x)) := by
  intro T BQ BC HQ HC RQ j compD
  have hcompEq : ∀ y : HQ m, compD y =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) m).mapIso
        (bettiHcCochainIso ℚ T)).toLinearEquiv y := by
    intro y
    have hhom : (Classical.choose (betti_hc_cochain_comparison ℚ) T).hom =
        (bettiHcCochainIso ℚ T).hom := by
      apply HomologicalComplex.hom_ext
      intro j
      ext φ
      have hspec := (Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1 T j φ
      rw [hspec]
      rfl
    have hiso : Classical.choose (betti_hc_cochain_comparison ℚ) T = bettiHcCochainIso ℚ T :=
      Iso.ext hhom
    show ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv y = _
    rw [hiso]
    rfl
  have hjC : ∀ y : HQ m, ((j m).hom y : HC m) =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) m).mapIso
          (singularCochainULiftIso ℂ T).1).hom.hom
        ((((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 m).hom)
          ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) m).mapIso
            (singularCochainULiftIso ℚ T).1).inv.hom y))) := fun y => rfl
  have hjUL : ∀ y, (((rationalToComplexBettiCoefficients T).1.2.1 m).hom y) =
      (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 m).hom y) := fun y =>
    LinearMap.congr_fun (congrArg (fun f => f.hom)
      ((rationalToComplexBettiCoefficients T).property.2.1 m)) y
  letI : ∀ U : Opens (ComplexPoint Y), ParacompactSpace U := fun U => openParacompactSpace Y U
  have heBeta : Function.Bijective
      (((rationalToComplexBettiCoefficients T).1.2.1 m).hom.liftBaseChange ℂ) :=
    bijective_liftBaseChange_rationalToComplexBettiCoefficients Y m
  have heDeRham : Function.Bijective ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ) :=
    HodgeAtoms.TwistInvariance.betti_deRham_complexification_bijective Y m
  let eULiftC : (HC m : Type) ≃ₗ[ℂ]
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op T) : Type) :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) m).mapIso
      (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
  let eBeta : (ℂ ⊗[ℚ]
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) m).obj (Opposite.op T) : Type)) ≃ₗ[ℂ]
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op T) : Type) :=
    LinearEquiv.ofBijective (((rationalToComplexBettiCoefficients T).1.2.1 m).hom.liftBaseChange ℂ)
      heBeta
  let eTensor := ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
        (singularCochainULiftIso ℚ T).1).toLinearEquiv.trans
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
        (bettiHcCochainIso ℚ T)).toLinearEquiv.trans
        (rationalCohomologyLinearEquivSingularCohomology Y m).symm)).baseChange ℚ ℂ _ _)
  let eDeRham := LinearEquiv.ofBijective
    ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ)
    heDeRham
  have s1 : ∀ z, ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) m).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).symm.toLinearEquiv
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) m).mapIso
          (singularCochainULiftIso ℂ T).1).hom.hom z) = z := by
    intro z
    simp only [Iso.toLinearEquiv_apply, Functor.mapIso_hom, Iso.symm_hom]
    have key : (HomologicalComplex.homologyMap (singularCochainULiftIso ℂ T).1.hom m) ≫
        (HomologicalComplex.homologyMap (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1.inv m) = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
    exact ConcreteCategory.congr_hom key z
  have hjUL' : ∀ y, (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom y) =
      (((singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint Y))).1.2 m).hom y) := fun y =>
    LinearMap.congr_fun (congrArg (fun f => f.hom)
      ((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).property.2.1 m)) y
  have s2 : ∀ (hf : Function.Bijective (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom.liftBaseChange ℂ)) (y : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) m).obj (Opposite.op T) : Type)),
      (LinearEquiv.ofBijective (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom.liftBaseChange ℂ) hf).symm ((((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 m).hom y)) = (1 : ℂ) ⊗ₜ[ℚ] y := by
    intro hf y
    refine Iff.mpr (LinearEquiv.symm_apply_eq (e := LinearEquiv.ofBijective (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom.liftBaseChange ℂ) hf)) ?_
    show ((((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 m).hom y)) =
      (LinearEquiv.ofBijective (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom.liftBaseChange ℂ)
        hf) ((1 : ℂ) ⊗ₜ[ℚ] y)
    simp only [hjUL', LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul]
    exact (one_smul ℂ _).symm
  have s3 : ∀ w, ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
        (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).toLinearEquiv
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
          (singularCochainULiftIso ℚ T).1).inv.hom w)) = w := by
    intro w
    simp only [Iso.toLinearEquiv_apply, Functor.mapIso_hom]
    have key : (HomologicalComplex.homologyMap (singularCochainULiftIso ℚ T).1.inv m) ≫
        (HomologicalComplex.homologyMap (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1.hom m) = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id, HomologicalComplex.homologyMap_id]
    exact ConcreteCategory.congr_hom key w
  have s5 : ∀ (hf : Function.Bijective (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom.liftBaseChange ℂ)) (w : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) m).obj (Opposite.op T) : Type)),
      ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).toLinearEquiv.trans
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
          (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y)))).toLinearEquiv.trans
          (rationalCohomologyLinearEquivSingularCohomology Y m).symm)).baseChange ℚ ℂ _ _)
        ((1 : ℂ) ⊗ₜ[ℚ] w) =
          (1 : ℂ) ⊗ₜ[ℚ] ((rationalCohomologyLinearEquivSingularCohomology Y m).symm
            (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
              (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y)))).toLinearEquiv
              (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
                (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).toLinearEquiv w))) := by
    intro hf w
    apply LinearEquiv.baseChange_tmul
  have s4 : ∀ (hf : Function.Bijective ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ)) z,
      (LinearEquiv.ofBijective ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ) hf)
        ((1 : ℂ) ⊗ₜ[ℚ] z) = (fieldToDeRhamCohomologyLinear ℚ Y m) z := by
    intro hf z
    simp
  rw [singularToDeRhamComparison_eq]
  dsimp only
  simp only [hjC]
  rw [hcompEq]
  refine Eq.trans (LinearEquiv.trans_apply _) ?_
  refine Eq.trans (LinearEquiv.trans_apply _) ?_
  refine Eq.trans (LinearEquiv.trans_apply _) ?_
  trans (LinearEquiv.ofBijective ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ) heDeRham) ((LinearEquiv.baseChange ℚ ℂ _ _ ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).toLinearEquiv).trans ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y)))).toLinearEquiv).trans (rationalCohomologyLinearEquivSingularCohomology Y m).symm))) ((LinearEquiv.ofBijective (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom.liftBaseChange ℂ) heBeta).symm (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 m).hom ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (singularCochainULiftIso ℚ T).1).inv).hom x))))
  · refine congrArg (fun w => (LinearEquiv.ofBijective ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ) heDeRham) w) ?_
    congr 1
    refine congrArg (fun w => (LinearEquiv.ofBijective (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 m).hom.liftBaseChange ℂ) heBeta).symm w) ?_
    exact s1 _
  · trans (LinearEquiv.ofBijective ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ) heDeRham) ((LinearEquiv.baseChange ℚ ℂ _ _ ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).toLinearEquiv).trans ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y)))).toLinearEquiv).trans (rationalCohomologyLinearEquivSingularCohomology Y m).symm))) ((1 : ℂ) ⊗ₜ[ℚ] ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (singularCochainULiftIso ℚ T).1).inv).hom x)))
    · refine congrArg (fun w => (LinearEquiv.ofBijective ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ) heDeRham) w) ?_
      refine congrArg (fun w => (LinearEquiv.baseChange ℚ ℂ _ _ ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).toLinearEquiv).trans ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y)))).toLinearEquiv).trans (rationalCohomologyLinearEquivSingularCohomology Y m).symm))) w) ?_
      exact s2 heBeta _
    · trans (LinearEquiv.ofBijective ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ) heDeRham) ((1 : ℂ) ⊗ₜ[ℚ] ((rationalCohomologyLinearEquivSingularCohomology Y m).symm ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y)))).toLinearEquiv) ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).toLinearEquiv) ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso (singularCochainULiftIso ℚ T).1).inv).hom x)))))
      · refine congrArg (fun w => (LinearEquiv.ofBijective ((fieldToDeRhamCohomologyLinear ℚ Y m).liftBaseChange ℂ) heDeRham) w) ?_
        exact s5 heBeta _
      · rw [s3]
        refine Eq.trans (s4 heDeRham _) ?_
        simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, one_smul, LinearEquiv.coe_toLinearMap]
        congr 1



end HodgeAtoms
