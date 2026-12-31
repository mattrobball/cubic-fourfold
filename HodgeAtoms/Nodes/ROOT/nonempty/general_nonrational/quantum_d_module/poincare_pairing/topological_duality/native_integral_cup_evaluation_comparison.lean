module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.native_integral_cup_evaluation_comparison.native_integral_cochain_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.native_integral_cup_evaluation_comparison.native_integral_kronecker_evaluation
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralChains

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular HomologicalComplex

attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- The canonical cochain comparison preserves cup products and their evaluations on
integral homology classes. -/
@[blueprint "native_integral_cup_evaluation_comparison"]
theorem nativeIntegralCupEvaluationComparison (K : Type) [Field K] (T : TopCat.{0}) :
    let B := ModuleCat.of ℤ (ULift.{0} ℤ)
    let V := ModuleCat.of ℤ K
    let U := ModuleCat.of K K
    let A := T.singularCochainComplex U K U
    let I := T.singularCochainComplex B ℤ V
    let F := ModuleCat.restrictScalars (algebraMap ℤ K)
    let A' := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj A
    let e := TopCat.singularCochainComplexIntChainsIso K T
    let h (j : ℕ) : F.obj (A.homology j) ≅ I.homology j :=
      ((A.sc j).mapHomologyIso F).symm ≪≫
        (homologyFunctor _ _ j).mapIso e
    let d : ∀ j : ℕ, A.homology j ≃+ I.homology j :=
      fun j => (h j).toLinearEquiv.toAddEquiv
    let e : ∀ j : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) j).obj (Opposite.op T) ≃ₗ[K] Cohomology K T j :=
      fun j =>
        ((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) j).mapIso
            (Classical.choose (betti_hc_cochain_comparison K) T))).toLinearEquiv
    ∃ d₁ : ∀ j : ℕ, A.homology j ≃+ I.homology j,
      d₁ = d ∧
      (∀ (p q n : ℕ) (hpq : p + q = n)
        (α : (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) p).obj (Opposite.op T))
        (β : (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) q).obj (Opposite.op T)),
        d₁ n (T.singularCup K (R := ModuleCat.of K K) (S := ModuleCat.of K K)
          (T := ModuleCat.of K K) (M := ModuleCat.of K K) (N := ModuleCat.of K K)
          (P := ModuleCat.of K K) (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom p q n hpq α β) =
        T.singularCup ℤ (R := B) (S := B) (T := B) (M := V) (N := V) (P := V)
          TauCeti.integralCoeffComul (ModuleCat.ofHom (LinearMap.mul' ℤ K))
          p q n hpq (d₁ p α) (d₁ q β)) ∧
      (∀ (p q n : ℕ) (hpq : p + q = n)
        (α : (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) p).obj (Opposite.op T))
        (β : (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) q).obj (Opposite.op T))
        (z : ((TopCat.toSSet.obj T).homology B n : ModuleCat ℤ)),
        cohomologyEquivDualHomology K T (p + q)
          (e (p + q) (T.singularCup K (R := ModuleCat.of K K)
            (S := ModuleCat.of K K) (T := ModuleCat.of K K)
            (M := ModuleCat.of K K) (N := ModuleCat.of K K) (P := ModuleCat.of K K)
            (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
            p q (p + q) rfl α β))
          (hpq.symm ▸ (generalChainCoefficientChange.1 (Int.castRingHom K)).2.2.2.1 T n
            ((TauCeti.uliftIntHomologyIso T n).hom z)) =
        (let γ := T.singularCup ℤ (R := B) (S := B) (T := B) (M := V) (N := V) (P := V)
            TauCeti.integralCoeffComul (ModuleCat.ofHom (LinearMap.mul' ℤ K))
            p q n hpq (d₁ p α) (d₁ q β)
         (@TopCat.singularKronecker (ModuleCat ℤ) _ _ _ B V T ℤ _
           Linear.preadditiveIntLinear n γ).hom z)) := by
  let B := ModuleCat.of ℤ (ULift.{0} ℤ)
  let V := ModuleCat.of ℤ K
  let U := ModuleCat.of K K
  let A := T.singularCochainComplex U K U
  let I := T.singularCochainComplex B ℤ V
  let F := ModuleCat.restrictScalars (algebraMap ℤ K)
  let A' := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj A
  let e := TopCat.singularCochainComplexIntChainsIso K T
  let h (j : ℕ) : F.obj (A.homology j) ≅ I.homology j :=
    ((A.sc j).mapHomologyIso F).symm ≪≫
      (homologyFunctor _ _ j).mapIso e
  let d : ∀ j : ℕ, A.homology j ≃+ I.homology j :=
    fun j => (h j).toLinearEquiv.toAddEquiv
  exact ⟨d, rfl, nativeIntegralCochainIsomorphism K T,
    nativeIntegralKroneckerEvaluation K T⟩

end HodgeAtoms
