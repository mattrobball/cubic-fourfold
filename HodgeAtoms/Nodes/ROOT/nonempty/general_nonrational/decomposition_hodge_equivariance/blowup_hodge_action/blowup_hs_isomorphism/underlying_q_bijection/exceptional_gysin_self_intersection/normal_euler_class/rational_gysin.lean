module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.coefficient_naturality.gysin_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The comparison of the two models of cohomology carries the rational image of an integral class
to the image under the integral coefficient map. -/
private theorem cochainModelComparison_integralToRationalCohomology (T : TopCat.{0}) (n : ℕ)
    (a : Cohomology ℤ T n) :
    (cochainModelComparison ℚ T n).hom (integralToRationalCohomology T n a) =
      (integralCoefficientMap T n).hom ((cochainModelComparison ℤ T n).hom a) :=
  (congrArg (fun x ↦ (cochainModelComparison ℚ T n).hom x)
    (integralToRationalCohomology_apply T n a)).trans
    (Iso.inv_hom_id_apply (cochainModelComparison ℚ T n) _)

/-- The rational image of integral classes is natural for pullback. -/
theorem cohomologyMap_integralToRationalCohomology {A T : TopCat.{0}} (j : A ⟶ T) (n : ℕ)
    (a : Cohomology ℤ T n) :
    cohomologyMap ℚ n j (integralToRationalCohomology T n a) =
      integralToRationalCohomology A n (cohomologyMap ℤ n j a) := by
  apply (cochainModelComparison ℚ A n).toLinearEquiv.injective
  refine (rationalCochainModelComparison_naturality n j _).trans ?_
  refine Eq.trans ?_ (cochainModelComparison_integralToRationalCohomology A n _).symm
  refine Eq.trans ?_ (integralCoefficientMap_cochainModelComparison_natural n j a).symm
  exact congrArg (fun x ↦ TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ) j n x) (cochainModelComparison_integralToRationalCohomology T n a)

/-- Extension of coefficients from rational to complex cohomology is injective. -/
private theorem rationalToComplexCohomology_injective (T : TopCat.{0}) (n : ℕ) :
    Function.Injective (rationalToComplexCohomology T n) := by
  let e (K : Type) [Field K] := (HomologicalComplex.homologyFunctor (ModuleCat.{0} K)
    (ComplexShape.up ℕ) n).mapIso (singularCochainULiftIso K T).1
  intro x y h
  rw [rationalToComplexCohomology_apply, rationalToComplexCohomology_apply] at h
  apply (e ℚ).symm.toLinearEquiv.injective
  apply singularCoefficientChange_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective T n
  apply (e ℂ).toLinearEquiv.injective
  exact h

/-- Complexification in terms of the coefficient map between the lifted cochain models. -/
private theorem rationalToComplexCohomology_eq_betti (T : TopCat.{0}) (n : ℕ)
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) :
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1).hom
      (((rationalToComplexBettiCoefficients T).1.2.1 n)
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).inv x))) =
      rationalToComplexCohomology T n x := by
  rw [rationalToComplexCohomology_apply, (rationalToComplexBettiCoefficients T).2.2.1 n]
  simp [Functor.mapIso_inv, Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map]
  rfl

/-- The complex image of an integral class is the complexification of its rational image. -/
private theorem rationalToComplexCohomology_integralCoefficientMap (T : TopCat.{0}) (n : ℕ)
    (a : Cohomology ℤ T n) :
    rationalToComplexCohomology T n
        ((integralCoefficientMap T n).hom ((cochainModelComparison ℤ T n).hom a)) =
      complexIntegralClass T n a :=
  (rationalToComplexCohomology_eq_betti T n _).symm.trans (complexIntegralClass_eq T n a).symm

/-- The two comparisons between the models of rational cohomology are inverse to each other. -/
private theorem bettiHcCochainIso_cochainModelComparison (T : TopCat.{0}) (n : ℕ)
    (x : Cohomology ℚ T n) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℚ T)).toLinearEquiv ((cochainModelComparison ℚ T n).hom x) = x := by
  simp [cochainModelComparison_eq_homologyMapIso, HomologicalComplex.homologyMapIso]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
    HomologicalComplex.homologyMap_id]
  rfl

/-- The comparison of models carries the oriented pushforward to the pushforward of Tau Ceti's
Betti cohomology. -/
private theorem cochainModelComparison_gysin (d x : ℕ) (D X : Type) [TopologicalSpace D]
    [T2Space D] [ChartedSpace (Fin d → ℝ) D] [CompactSpace D] [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ) (hshift : m + x = t + d)
    (γ : Cohomology ℚ (TopCat.of D) m) :
    (cochainModelComparison ℚ (TopCat.of X) t).hom
        (complexOrientedGysinPushforwardNat ℚ d x D X oD oX j m t hshift γ) =
      bettiOrientedGysinPushforward ℚ d x D X oD oX j m t hshift
        ((cochainModelComparison ℚ (TopCat.of D) m).hom γ) := by
  apply ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) t).mapIso
    (bettiHcCochainIso ℚ (TopCat.of X))).toLinearEquiv.injective
  refine (bettiHcCochainIso_cochainModelComparison (TopCat.of X) t _).trans ?_
  refine Eq.trans ?_ (bettiOrientedGysinPushforward_eq_nat ℚ d x D X oD oX j m t hshift _).symm
  exact congrArg _ (bettiHcCochainIso_cochainModelComparison (TopCat.of D) m γ).symm

/-- Complexification commutes with the pushforward of Betti cohomology. -/
private theorem rationalToComplexCohomology_gysin (d x : ℕ) (D X : Type) [TopologicalSpace D]
    [T2Space D] [ChartedSpace (Fin d → ℝ) D] [CompactSpace D] [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ) (hshift : m + x = t + d)
    (a : (TopCat.of D).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m) :
    rationalToComplexCohomology (TopCat.of X) t
        (bettiOrientedGysinPushforward ℚ d x D X oD oX j m t hshift a) =
      bettiOrientedGysinPushforward ℂ d x D X oD oX j m t hshift
        (rationalToComplexCohomology (TopCat.of D) m a) := by
  have h := coefficientNaturality_gysin d x D X oD oX j m t hshift a
  dsimp only at h
  rw [rationalToComplexCohomology_eq_betti, rationalToComplexCohomology_eq_betti] at h
  exact h

/-- **Descent of the class of a divisor to rational coefficients.** If the pushforward of `1` in
complex Betti cohomology is the complex image of an integral class of degree two, then the
pushforward of `1` in rational cohomology is the rational image of that class. -/
theorem complexOrientedGysinPushforwardNat_unit_eq_of_complex (d x : ℕ) (D X : Type)
    [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (t : ℕ) (hshift : 0 + x = t + d)
    (a : Cohomology ℤ (TopCat.of X) t)
    (h : bettiOrientedGysinPushforward ℂ d x D X oD oX j 0 t hshift
      (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of D)) =
        complexIntegralClass (TopCat.of X) t a) :
    complexOrientedGysinPushforwardNat ℚ d x D X oD oX j 0 t hshift
        (cohomologyUnitZero ℚ (TopCat.of D)) =
      integralToRationalCohomology (TopCat.of X) t a := by
  have hone : (cochainModelComparison ℚ (TopCat.of D) 0).hom
      (cohomologyUnitZero ℚ (TopCat.of D)) =
        TopCat.singularCohomologyZeroOne (k := ℚ) (TopCat.of D) := by
    refine (congrArg (cochainModelComparison ℚ (TopCat.of D) 0).hom
      (cochainModelComparison_symm_singularCohomologyZeroOne ℚ (TopCat.of D)).symm).trans ?_
    exact Iso.inv_hom_id_apply (cochainModelComparison ℚ (TopCat.of D) 0) _
  apply (cochainModelComparison ℚ (TopCat.of X) t).toLinearEquiv.injective
  apply rationalToComplexCohomology_injective (TopCat.of X) t
  refine (congrArg (rationalToComplexCohomology (TopCat.of X) t)
    ((cochainModelComparison_gysin d x D X oD oX j 0 t hshift _).trans
      (congrArg _ hone))).trans ?_
  refine (rationalToComplexCohomology_gysin d x D X oD oX j 0 t hshift _).trans ?_
  refine (congrArg (bettiOrientedGysinPushforward ℂ d x D X oD oX j 0 t hshift)
    (ChernPairing.changeQC_zeroOne (TopCat.of D))).trans ?_
  refine h.trans ((rationalToComplexCohomology_integralCoefficientMap (TopCat.of X) t a).symm.trans
    (congrArg (rationalToComplexCohomology (TopCat.of X) t) ?_))
  exact (cochainModelComparison_integralToRationalCohomology (TopCat.of X) t a).symm

end HodgeAtoms
