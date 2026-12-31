module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.lof_mem_canonical_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.singular_to_de_rham_j_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.exceptional_hyperplane_hodge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class

import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

/-- Cup product with `p^l`, composed with the identification of rational singular
cohomology with `Cohomology`, sends the canonical `(a-l, b-l)` piece in degree `d`
into the canonical `(a, b)` piece in degree `2l+d`, where `p` is the rational first
Chern class of an invertible sheaf `L`. -/
@[blueprint "cup_step_lof_mem"]
theorem cupStep_lof_mem_canonicalPiece
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (dY : ℕ) [SmoothOfRelativeDimension dY Y.hom]
    [IsManifold 𝓘(ℝ, Fin dY → ℂ) ∞ (ComplexPoint Y)] [CompactSpace (ComplexPoint Y)]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [IsManifold 𝓘(ℂ, Fin dY → ℂ) ω (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (l d : ℕ) (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint Y)) d : Type)) :
    let T : TopCat := TopCat.of (ComplexPoint Y)
    let BQ := ModuleCat.of ℚ ℚ
    let HQ : ℕ → ModuleCat ℚ := fun n => T.singularCohomology BQ ℚ BQ n
    let compD : ∀ j : ℕ, HQ j ≃ₗ[ℚ] Cohomology ℚ T j :=
      fun j => ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv
    let pL : Cohomology ℚ T 2 :=
      (integralToRationalCohomology T 2) (algebraicLineBundleFirstChernClass Y dY L)
    let c : HQ 2 := (compD 2).symm pL
    let pPow : HQ (2 * l) := (singularCohomologyCupPower T (K := ℚ) c).1 l
    let cupQ : Cohomology ℚ T d →ₗ[ℚ] Cohomology ℚ T (2 * l + d) :=
      (compD (2 * l + d)).toLinearMap ∘ₗ
        (T.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom (2 * l) d (2 * l + d) rfl
          pPow) ∘ₗ (compD d).symm.toLinearMap
    (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type)) d).baseChange ℂ ξ ∈
        (canonicalRationalHodgeStructure Y).piece (a - l, b - l) →
      (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type))
          (2 * l + d)).baseChange ℂ ((cupQ).baseChange ℂ ξ) ∈
        (canonicalRationalHodgeStructure Y).piece (a, b) := by
  intro T BQ HQ compD pL c pPow cupQ hξ
  let BC := ModuleCat.of ℂ ℂ
  let HC : ℕ → ModuleCat ℂ := fun n => T.singularCohomology BC ℂ BC n
  let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
  let j : ∀ n : ℕ, HQ n ⟶ RQ.obj (HC n) := fun n =>
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℚ T).1).inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
        RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
          n).mapIso (singularCochainULiftIso ℂ T).1).hom
  let hodge := (deRhamClass (E := Fin dY → ℂ) (ComplexPoint Y)).2
  have hcompEq : ∀ (m : ℕ) (y : HQ m), compD m y =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) m).mapIso
        (bettiHcCochainIso ℚ T)).toLinearEquiv y := by
    intro m y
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
  have hjC : ∀ (m : ℕ) (y : HQ m), ((j m).hom y : HC m) =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) m).mapIso
          (singularCochainULiftIso ℂ T).1).hom.hom
        ((((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 m).hom)
          ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) m).mapIso
            (singularCochainULiftIso ℚ T).1).inv.hom y))) := fun m y => rfl
  have hjUL : ∀ (m : ℕ) (y), (((rationalToComplexBettiCoefficients T).1.2.1 m).hom y) =
      (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 m).hom y) := fun m y =>
    LinearMap.congr_fun (congrArg (fun f => f.hom)
      ((rationalToComplexBettiCoefficients T).property.2.1 m)) y
  have hcompDc : compD 2 c = pL := LinearEquiv.apply_symm_apply (compD 2) pL
  have hbettiC : ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (bettiHcCochainIso ℚ T)).toLinearEquiv c
      = (cochainModelComparison ℚ T 2).inv.hom
          ((integralCoefficientMap T 2).hom
            ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass Y dY L))) := by
    rw [← hcompEq 2 c, hcompDc]
    show integralToRationalCohomology T 2 _ = _
    rw [integralToRationalCohomology_apply]
  have hcEq : c = (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass Y dY L)) := by
    apply ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
      (bettiHcCochainIso ℚ T)).toLinearEquiv.injective
    rw [hbettiC, cochainModelComparison_eq_homologyMapIso]
    simp only [HomologicalComplex.homologyMapIso_inv, Iso.symm_inv, Functor.mapIso_hom,
      Iso.toLinearEquiv_apply]
    show _ = ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (bettiHcCochainIso ℚ T)).hom.hom _
    rw [Functor.mapIso_hom]
    rfl
  have hjc : ((j 2).hom c : HC 2)
      = complexIntegralClass T 2 (algebraicLineBundleFirstChernClass Y dY L) := by
    rw [hjC 2 c, complexIntegralClass_eq, hcEq]
    congr 1
  have hcHodge : ((j 2).hom c : HC 2) ∈ hodge 1 1 :=
    hjc ▸ exceptional_hyperplane_hodge Y dY L
  obtain ⟨φ, hφbij, hφform, hcompAll⟩ :=
    (cupByHodgeClassPower Y ⟨inferInstance, inferInstance⟩ dY).2 c hcHodge
  obtain ⟨hpowEq, hcomm, htype, -⟩ := ((hcompAll l (d : ℤ)).1 (by exact_mod_cast Nat.zero_le d))
  dsimp only at hcomm htype
  simp only [Int.toNat_natCast] at hcomm htype
  have hΨz : ∀ (z : ℂ) (x : (Cohomology ℚ T d : Type)),
      ((φ d).comp ((compD d).symm.toLinearMap.baseChange ℂ)) (z ⊗ₜ[ℚ] x)
        = z • (((j d).hom ((compD d).symm x)) : HC d) := by
    intro z x
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, hφform, LinearEquiv.coe_toLinearMap]
    rfl
  have hΨΦ : ∀ ξ : ℂ ⊗[ℚ] (Cohomology ℚ T d : Type),
      singularToDeRhamComparison Y d
          (((φ d).comp ((compD d).symm.toLinearMap.baseChange ℂ)) ξ)
        = (((fieldToDeRhamCohomologyLinear ℚ Y d).comp
            (rationalCohomologyLinearEquivSingularCohomology Y d).symm.toLinearMap).liftBaseChange ℂ) ξ := by
    intro ξ
    induction ξ using TensorProduct.inductionOn with
    | tmul z x =>
      rw [hΨz]
      refine Eq.trans (map_smul _ _ _) ?_
      rw [LinearMap.liftBaseChange_tmul]
      congr 1
      have hj1 := singularToDeRhamComparison_j_eq Y d ((compD d).symm x)
      refine Eq.trans hj1 ?_
      simp only [LinearMap.liftBaseChange_tmul, one_smul]
      congr 1
      exact LinearEquiv.apply_symm_apply _ _
    | add ξ₁ ξ₂ h₁ h₂ =>
      exact (congrArg _ (map_add _ ξ₁ ξ₂)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm))
  have hΦcupMap : (((fieldToDeRhamCohomologyLinear ℚ Y (2 * l + d)).comp
        (rationalCohomologyLinearEquivSingularCohomology Y (2 * l + d)).symm.toLinearMap).liftBaseChange ℂ).comp
        (cupQ.baseChange ℂ)
      = (singularToDeRhamComparison Y (2 * l + d)).toLinearMap.comp
        ((T.singularCup ℂ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * l) d (2 * l + d) rfl
            (((j (2 * l)).hom ((singularCohomologyCupPower T (K := ℚ) c).1 l) : HC (2 * l)))).comp
          ((φ d).comp ((compD d).symm.toLinearMap.baseChange ℂ))) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z x
    have hchoose : (Classical.choose (betti_hc_cochain_comparison ℚ) T).hom
        = (bettiHcCochainIso ℚ T).hom := by
      apply HomologicalComplex.hom_ext
      intro j
      ext φ
      have hspec := (Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1 T j φ
      rw [hspec]
      rfl
    have hj1 := singularToDeRhamComparison_j_eq Y (2 * l + d)
      ((T.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom (2 * l) d (2 * l + d) rfl
        ((singularCohomologyCupPower T (K := ℚ) c).1 l)) ((compD d).symm x))
    have hstep : ((fieldToDeRhamCohomologyLinear ℚ Y (2 * l + d)).comp
          (rationalCohomologyLinearEquivSingularCohomology Y (2 * l + d)).symm.toLinearMap) (cupQ x)
        = singularToDeRhamComparison Y (2 * l + d)
          ((T.singularCup ℂ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * l) d (2 * l + d) rfl
            (((j (2 * l)).hom ((singularCohomologyCupPower T (K := ℚ) c).1 l) : HC (2 * l))))
          (((j d).hom ((compD d).symm x)) : HC d)) := by
      refine Eq.trans ?_ (congrArg (fun w : HC (2 * l + d) =>
        singularToDeRhamComparison Y (2 * l + d) w) (hcomm ((compD d).symm x)))
      refine Eq.trans ?_ hj1.symm
      simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        one_smul]
      rw [show cupQ x = compD (2 * l + d)
          ((T.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom (2 * l) d (2 * l + d) rfl
            ((singularCohomologyCupPower T (K := ℚ) c).1 l)) ((compD d).symm x)) from rfl,
        hcompEq]
    show (((fieldToDeRhamCohomologyLinear ℚ Y (2 * l + d)).comp
          (rationalCohomologyLinearEquivSingularCohomology Y (2 * l + d)).symm.toLinearMap).liftBaseChange ℂ)
          ((cupQ.baseChange ℂ) (z ⊗ₜ[ℚ] x))
        = singularToDeRhamComparison Y (2 * l + d)
          ((T.singularCup ℂ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * l) d (2 * l + d) rfl
              (((j (2 * l)).hom ((singularCohomologyCupPower T (K := ℚ) c).1 l) : HC (2 * l))))
            (((φ d).comp ((compD d).symm.toLinearMap.baseChange ℂ)) (z ⊗ₜ[ℚ] x)))
    have hcupΨ : (T.singularCup ℂ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * l) d (2 * l + d) rfl
            (((j (2 * l)).hom ((singularCohomologyCupPower T (K := ℚ) c).1 l) : HC (2 * l))))
          (((φ d).comp ((compD d).symm.toLinearMap.baseChange ℂ)) (z ⊗ₜ[ℚ] x))
        = (T.singularCup ℂ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * l) d (2 * l + d) rfl
            (((j (2 * l)).hom ((singularCohomologyCupPower T (K := ℚ) c).1 l) : HC (2 * l))))
          (z • (((j d).hom ((compD d).symm x)) : HC d)) :=
      congrArg _ (hΨz z x)
    refine Eq.trans ?_ (congrArg (singularToDeRhamComparison Y (2 * l + d)) hcupΨ).symm
    rw [LinearMap.baseChange_tmul]
    refine Eq.trans (LinearMap.liftBaseChange_tmul ℂ
      ((fieldToDeRhamCohomologyLinear ℚ Y (2 * l + d)).comp
        (rationalCohomologyLinearEquivSingularCohomology Y (2 * l + d)).symm.toLinearMap) z (cupQ x)) ?_
    refine Eq.trans (congrArg (z • ·) hstep) ?_
    exact (map_smul _ _ _).symm.trans (congrArg _ (map_smul _ _ _).symm)
  have hΦcup : ∀ ξ : ℂ ⊗[ℚ] (Cohomology ℚ T d : Type),
      (((fieldToDeRhamCohomologyLinear ℚ Y (2 * l + d)).comp
          (rationalCohomologyLinearEquivSingularCohomology Y (2 * l + d)).symm.toLinearMap).liftBaseChange ℂ)
          ((cupQ.baseChange ℂ) ξ)
        = singularToDeRhamComparison Y (2 * l + d)
          ((T.singularCup ℂ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
              (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * l) d (2 * l + d) rfl
              (((j (2 * l)).hom ((singularCohomologyCupPower T (K := ℚ) c).1 l) : HC (2 * l))))
            (((φ d).comp ((compD d).symm.toLinearMap.baseChange ℂ)) ξ)) :=
    fun ξ => LinearMap.congr_fun hΦcupMap ξ
  have hcast : ∀ {m n : ℕ} (e : m = n) (x : HC n) (S : Submodule ℂ (HC m)),
      x ∈ (e ▸ S) ↔ (e.symm ▸ x) ∈ S := by
    intro m n e x S
    cases e
    exact Iff.rfl
  have hcastSing : ∀ {m n : ℕ} (e : m = n) (x : HC n),
      singularToDeRhamComparison Y n x
        = (congrArg (fun k : ℕ => DeRhamHypercohomology Y (k : ℤ)) e) ▸
          singularToDeRhamComparison Y m (e.symm ▸ x) := by
    intro m n e x
    cases e
    rfl
  have hcastPieceMem : ∀ {m n : ℕ} (e : m = n) (p q : ℤ) (x : DeRhamHypercohomology Y (m : ℤ)),
      x ∈ hodgePiece Y p q (m : ℤ) →
        ((congrArg (fun k : ℕ => DeRhamHypercohomology Y (k : ℤ)) e) ▸ x)
          ∈ hodgePiece Y p q (n : ℤ) := by
    intro m n e p q x h
    cases e
    exact h
  rw [lof_mem_canonicalRationalHodgeStructure_piece_iff Y d (a - l) (b - l) ξ] at hξ
  rw [lof_mem_canonicalRationalHodgeStructure_piece_iff Y (2 * l + d) a b ((cupQ.baseChange ℂ) ξ)]
  rcases hξ with rfl | ⟨ha0, hb0, hdeg, hmem⟩
  · left
    simp
  subst hdeg
  right
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hpt := LinearMap.congr_fun
    (totalBettiToDeRham_comp_lof Y ((a - l).toNat + (b - l).toNat)) ξ
  simp only [LinearMap.comp_apply] at hpt
  rw [hpt] at hmem
  obtain ⟨w, hw, hwEq⟩ := Submodule.mem_map.mp hmem
  have hc := congrArg (DirectSum.component ℂ ℕ
    (fun i => DeRhamHypercohomology Y (i : ℤ)) ((a - l).toNat + (b - l).toNat)) hwEq
  simp only [DirectSum.component.lof_self] at hc
  rw [hc] at hw
  have hpiece := singularToDeRhamComparison_hodgePiece dY Y (a - l).toNat (b - l).toNat
  rw [show (((a - l).toNat : ℤ)) = a - l by omega,
    show (((b - l).toNat : ℤ)) = b - l by omega] at hpiece
  have hmemEq : ∀ {M : Type 1} [AddCommGroup M] [Module ℂ M] {x y : M} {S : Submodule ℂ M},
      x = y → y ∈ S → x ∈ S := by
    intro M _ _ x y S h hy
    rw [h]
    exact hy
  have hmemTransport : ∀ {M : Type} {N : Type 1} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]
      (f : M ≃ₗ[ℂ] N) {p : Submodule ℂ M} {q : Submodule ℂ N} (h : p.map f.toLinearMap = q)
      {x : M} {y : N}, f x = y → y ∈ q → x ∈ p := by
    intro M N _ _ _ _ f p q h x y hxy hy
    rw [← h] at hy
    obtain ⟨v, hv, hvEq⟩ := Submodule.mem_map.mp hy
    have hveq : v = x := f.injective (hvEq.trans hxy.symm)
    rwa [hveq] at hv
  have hΨmem : ((φ ((a - l).toNat + (b - l).toNat)).comp
        ((compD ((a - l).toNat + (b - l).toNat)).symm.toLinearMap.baseChange ℂ)) ξ
      ∈ hodge (a - l).toNat (b - l).toNat := by
    have hΨΦ' : singularToDeRhamComparison Y ((a - l).toNat + (b - l).toNat)
          (((φ ((a - l).toNat + (b - l).toNat)).comp ((compD ((a - l).toNat + (b - l).toNat)).symm.toLinearMap.baseChange ℂ)) ξ)
        = (letI : ∀ U : Opens (ComplexPoint Y), ParacompactSpace U :=
            fun U => openParacompactSpace Y U;
            (((fieldToDeRhamCohomologyLinear ℚ Y ((a - l).toNat + (b - l).toNat)).comp
              (rationalCohomologyLinearEquivSingularCohomology Y ((a - l).toNat + (b - l).toNat)).symm.toLinearMap).liftBaseChange ℂ) ξ) := by
      rw [hΨΦ ξ]
    have h3 := hw
    rw [← hpiece] at h3
    obtain ⟨v, hv, hvEq⟩ := Submodule.mem_map.mp h3
    simp only [LinearEquiv.coe_toLinearMap] at hvEq
    have hveq : v = ((φ ((a - l).toNat + (b - l).toNat)).comp
        ((compD ((a - l).toNat + (b - l).toNat)).symm.toLinearMap.baseChange ℂ)) ξ := by
      apply (singularToDeRhamComparison Y ((a - l).toNat + (b - l).toNat)).injective
      rw [hvEq, hΨΦ']
    rwa [hveq] at hv
  have he : ((a - l).toNat + l) + ((b - l).toNat + l)
      = 2 * l + ((a - l).toNat + (b - l).toNat) := by omega
  have hcupMem : (T.singularCup ℂ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * l)
        ((a - l).toNat + (b - l).toNat) (2 * l + ((a - l).toNat + (b - l).toNat)) rfl
        (((j (2 * l)).hom ((singularCohomologyCupPower T (K := ℚ) c).1 l) : HC (2 * l))))
      (((φ ((a - l).toNat + (b - l).toNat)).comp
        ((compD ((a - l).toNat + (b - l).toNat)).symm.toLinearMap.baseChange ℂ)) ξ)
    ∈ (he ▸ hodge ((a - l).toNat + l) ((b - l).toNat + l)) :=
    htype _ _ rfl (Submodule.mem_map.mpr ⟨_, hΨmem, rfl⟩)
  have hmemFinal : singularToDeRhamComparison Y (2 * l + ((a - l).toNat + (b - l).toNat))
        ((T.singularCup ℂ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * l)
          ((a - l).toNat + (b - l).toNat) (2 * l + ((a - l).toNat + (b - l).toNat)) rfl
          (((j (2 * l)).hom ((singularCohomologyCupPower T (K := ℚ) c).1 l) : HC (2 * l))))
        (((φ ((a - l).toNat + (b - l).toNat)).comp
          ((compD ((a - l).toNat + (b - l).toNat)).symm.toLinearMap.baseChange ℂ)) ξ))
      ∈ hodgePiece Y a b (((2 * l + ((a - l).toNat + (b - l).toNat) : ℕ)) : ℤ) := by
    have hpiece2 := singularToDeRhamComparison_hodgePiece dY Y
      ((a - l).toNat + l) ((b - l).toNat + l)
    rw [show ((((a - l).toNat + l : ℕ) : ℤ)) = a by omega,
      show ((((b - l).toNat + l : ℕ) : ℤ)) = b by omega] at hpiece2
    have hmemMap : singularToDeRhamComparison Y (((a - l).toNat + l) + ((b - l).toNat + l))
          (he.symm ▸ (T.singularCup ℂ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom (2 * l)
            ((a - l).toNat + (b - l).toNat) (2 * l + ((a - l).toNat + (b - l).toNat)) rfl
            (((j (2 * l)).hom ((singularCohomologyCupPower T (K := ℚ) c).1 l) : HC (2 * l))))
          (((φ ((a - l).toNat + (b - l).toNat)).comp
            ((compD ((a - l).toNat + (b - l).toNat)).symm.toLinearMap.baseChange ℂ)) ξ))
        ∈ hodgePiece Y a b ((((a - l).toNat + l) + ((b - l).toNat + l) : ℕ) : ℤ) := by
      rw [← hpiece2]
      exact Submodule.mem_map.mpr ⟨_, (hcast he _ _).mp hcupMem, rfl⟩
    rw [hcastSing he _]
    exact hcastPieceMem he a b _ hmemMap
  have hpt2 := LinearMap.congr_fun
    (totalBettiToDeRham_comp_lof Y (2 * l + ((a - l).toNat + (b - l).toNat))) ((cupQ.baseChange ℂ) ξ)
  simp only [LinearMap.comp_apply] at hpt2
  rw [hpt2, hΦcup ξ]
  exact Submodule.mem_map.mpr ⟨_, hmemFinal, rfl⟩

end HodgeAtoms
