module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.rational_cap_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.gysin_comparison
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing

public noncomputable section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "HQ" => ModuleCat.of ℚ ℚ
local notation "HC" => ModuleCat.of ℂ ℂ

/-- Both coefficient maps extend the coefficients of each singular simplex. -/
theorem rationalToKHomology_complex_apply (X : TopCat.{0}) (n : ℕ) (z : Homology ℚ X n) :
    (rationalToKHomology ℂ X n).hom z = qToCHomology X n z := by
  let F := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
  let coeff : HQ ⟶ F.obj HC :=
    ModuleCat.semilinearMapAddEquiv (algebraMap ℚ ℂ) _ _
      { toFun := algebraMap ℚ ℂ
        map_add' := (algebraMap ℚ ℂ).map_add
        map_smul' := (algebraMap ℚ ℂ).map_mul }
  have he :
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj X) ≫
        (SSet.chainComplexFunctorObjCompMapIso F HC).inv.app (TopCat.toSSet.obj X) =
      qToCChainMap X := by
    ext i : 1
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X)
    intro x
    rw [HomologicalComplex.comp_f, SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
      SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact (qToCChainGroup_iota X i x r).symm
  rw [rationalToKHomology_eq_chainMap]
  exact congrArg (fun f : QChains X ⟶ RestrictedCChains X =>
    (HomologicalComplex.homologyMap f n ≫ (restrictedCChainsHomologyIso X n).hom).hom z) he

/-- Complexifications of rational cohomology classes separate complex homology,
even when the rational homology basis is infinite. -/
theorem complexHomology_ext_rational (X : TopCat.{0}) (n : ℕ)
    {x y : Homology ℂ X n}
    (h : ∀ b : X.singularCohomology HQ ℚ HQ n,
      (X.singularKronecker ℂ n (rationalToComplexCohomology X n b)).hom x =
      (X.singularKronecker ℂ n (rationalToComplexCohomology X n b)).hom y) : x = y := by
  let B := Module.Free.chooseBasis ℚ (Homology ℚ X n)
  letI : Module ℚ ((CChains X).homology n) := Module.compHom _ (algebraMap ℚ ℂ)
  letI : IsScalarTower ℚ ℂ ((CChains X).homology n) := IsScalarTower.of_compHom ℚ ℂ _
  have bc : IsBaseChange ℂ (qToCHomology X n) := qToCHomology_isBaseChange X n
  let C := bc.basis B
  apply C.repr.injective
  apply Finsupp.ext
  intro i
  obtain ⟨b, hb⟩ := X.singularKronecker_surjective HQ HQ n (ModuleCat.ofHom (B.coord i))
  have hi : (X.singularKronecker ℂ n (rationalToComplexCohomology X n b)).hom =
      C.coord i := by
    apply bc.algHom_ext
    intro w
    let z : Homology ℚ X n := w
    have e := (mixedKroneckerPairing_apply ℂ X n (rationalToComplexCohomology X n b) z).symm.trans
      (ChernPairing.changeQC_mixedKronecker X n b z)
    rw [rationalToKHomology_complex_apply, hb] at e
    exact e.trans (bc.basis_repr_comp_apply B z i).symm
  exact (DFunLike.congr_fun hi.symm x).trans ((h b).trans (DFunLike.congr_fun hi y))

/-- Extension to complex coefficients commutes with cap product in every degree. -/
theorem qToCHomology_singularCap (X : TopCat.{0}) (p q n : ℕ) (hn : p + q = n)
    (a : X.singularCohomology HQ ℚ HQ p) (z : Homology ℚ X n) :
    qToCHomology X q ((X.singularCap ℚ (λ_ HQ).inv (λ_ HQ).hom p q n hn a).hom z) =
      (X.singularCap ℂ (λ_ HC).inv (λ_ HC).hom p q n hn
        (rationalToComplexCohomology X p a)).hom (qToCHomology X n z) := by
  subst n
  apply complexHomology_ext_rational
  intro b
  have he := mixedKronecker_rationalToComplex_cup X p q a b z
  rw [mixedKroneckerPairing_apply, rationalToKHomology_complex_apply,
    mixedKroneckerPairing_rat_apply] at he
  have ec := (canonical_cohomology_cap_evaluation_comparison ℂ X).2.2.2.2 p q
    (rationalToComplexCohomology X p a) (rationalToComplexCohomology X q b)
    (qToCHomology X (p + q) z)
  have eq := (canonical_cohomology_cap_evaluation_comparison ℚ X).2.2.2.2 p q a b z
  have eb := ChernPairing.changeQC_mixedKronecker X q b
    ((X.singularCap ℚ (λ_ HQ).inv (λ_ HQ).hom p q (p + q) rfl a).hom z)
  rw [mixedKroneckerPairing_apply, rationalToKHomology_complex_apply] at eb
  exact eb.trans ((congrArg (algebraMap ℚ ℂ) eq.symm).trans (he.symm.trans ec))

/-- In particular the degree-two operation on rational cycle classes becomes
the cap product with the complex image of the integral class. -/
theorem qToCHomology_rationalCapTwo (X : TopCat.{0}) (m : ℕ)
    (c : Cohomology ℤ X 2) (z : Homology ℚ X (2 * (m + 1))) :
    qToCHomology X (2 * m) (rationalCapTwo X m c z) =
      (X.singularCap ℂ (λ_ HC).inv (λ_ HC).hom 2 (2 * m) (2 * (m + 1)) (by omega)
        (complexIntegralClass X 2 c)).hom (qToCHomology X (2 * (m + 1)) z) := by
  have hc : complexIntegralClass X 2 c = rationalToComplexCohomology X 2
      ((integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom c)) := by
    exact (complexIntegralClass_eq X 2 c).trans
      (rationalToComplexCohomology_eq_unliftCoeff X 2
        ((integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom c))).symm
  rw [hc, rationalCapTwo_apply]
  exact qToCHomology_singularCap X 2 (2 * m) _ (by omega) _ z

end HodgeAtoms
