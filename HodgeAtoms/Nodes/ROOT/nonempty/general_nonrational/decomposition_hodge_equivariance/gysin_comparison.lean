module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1.api
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped DirectSum TensorProduct Classical Manifold ContDiff

namespace HodgeAtoms

/-- The rational cochain model comparison is inverse to the `bettiHcCochainIso` induced
isomorphism on cohomology. -/
theorem bettiHcCochainIso_cochainModelComparison
    (K : Type) [Field K] (T : TopCat.{0}) (n : ℕ)
    (x : AlgebraicTopology.Singular.Cohomology K T n) :
    ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso K T)).toLinearEquiv
      ((cochainModelComparison K T n).hom x) = x := by
  rw [cochainModelComparison_eq_homologyMapIso]
  simp [HomologicalComplex.homologyMapIso]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
    HomologicalComplex.homologyMap_id]
  rfl

/-- On an unlifted rational cohomology class, rational-to-complex change of coefficients is
the composite through the two ULift comparisons and the coefficient change. -/
theorem rationalToComplexCohomology_eq_unliftCoeff (T : TopCat.{0}) (n : ℕ)
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) :
    rationalToComplexCohomology T n x =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1).hom)
        (((rationalToComplexBettiCoefficients T).1.2.1 n).hom
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ T).1).inv.hom x)) := by
  rw [rationalToComplexCohomology_apply, (rationalToComplexBettiCoefficients T).2.2.1 n]
  rfl

/-- The cochain-model comparison carries the natural-indexed complex oriented Gysin
pushforward to the Betti oriented Gysin pushforward. -/
theorem cochainModelComparison_gysin
    (d x : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ) (hshift : m + x = t + d)
    (γ : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of D) m) :
    (cochainModelComparison ℚ (TopCat.of X) t).hom
        (complexOrientedGysinPushforwardNat ℚ d x D X oD oX j m t hshift γ) =
      bettiOrientedGysinPushforward ℚ d x D X oD oX j m t hshift
        ((cochainModelComparison ℚ (TopCat.of D) m).hom γ) := by
  apply ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) t).mapIso
    (bettiHcCochainIso ℚ (TopCat.of X))).toLinearEquiv.injective
  refine (bettiHcCochainIso_cochainModelComparison ℚ (TopCat.of X) t _).trans ?_
  refine Eq.trans ?_ (bettiOrientedGysinPushforward_eq_nat ℚ d x D X oD oX j m t hshift _).symm
  exact congrArg _ (bettiHcCochainIso_cochainModelComparison ℚ (TopCat.of D) m γ).symm

/-- Rational-to-complex comparison commutes with the natural-indexed complex oriented
Gysin pushforward, yielding the complex Betti oriented Gysin pushforward. -/
theorem rationalToComplexComparison_complexOrientedGysinPushforwardNat
    (d x : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ) (hshift : m + x = t + d)
    (γ : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of D) m) :
    rationalToComplexComparison (TopCat.of X) t
        (complexOrientedGysinPushforwardNat ℚ d x D X oD oX j m t hshift γ) =
      bettiOrientedGysinPushforward ℂ d x D X oD oX j m t hshift
        (rationalToComplexComparison (TopCat.of D) m γ) := by
  simp only [rationalToComplexComparison_apply]
  rw [cochainModelComparison_gysin]
  have hg := coefficientNaturality_gysin d x D X oD oX j m t hshift
    ((cochainModelComparison ℚ (TopCat.of D) m).hom γ)
  have hcoeff : ∀ (T : TopCat.{0}) (n : ℕ)
      (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1).hom)
        (((rationalToComplexBettiCoefficients T).1.2.1 n).hom
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ T).1).inv.hom a)) =
        rationalToComplexCohomology T n a :=
    fun T n a => (rationalToComplexCohomology_eq_unliftCoeff T n a).symm
  dsimp only at hg
  rw [hcoeff] at hg
  exact hg

/-- Rational-to-complex comparison commutes with degree transports of cohomology
classes. -/
theorem rationalToComplexComparison_eqToHom_cast
    (T : TopCat.{0}) {a b : ℕ} (h : a = b)
    (x : AlgebraicTopology.Singular.Cohomology ℚ T a) :
    rationalToComplexComparison T b
        ((@eqToHom (ModuleCat ℚ) _ _ _
          (congrArg (fun n => (AlgebraicTopology.Singular.Cohomology ℚ T n : ModuleCat ℚ)) h)).hom x) =
      (@eqToHom (ModuleCat ℂ) _ _ _
        (congrArg (fun n => (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n : ModuleCat ℂ)) h)).hom
        (rationalToComplexComparison T a x) := by
  subst h
  rfl

end HodgeAtoms
