module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».thom_class.ulift_integral_cohomology_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import TauCeti.CategoryTheory.Linear.Int

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace HodgeAtoms

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

/-- Compare the image of an integral cup product with the graded multiplication: the map
lifts integral coefficients, changes them along `ℤ → k` and removes the lift on `k`. -/
theorem coefficientChangeCup (X : TopCat.{0}) (k : Type) [CommRing k] :
    let H (n : ℕ) := X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
    let f (n : ℕ) (a : X.integralCohomology n) : H n :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k X).1).hom
          (((singularCoefficientChange (Int.castRingHom k) X).1.2 n).hom
            ((X.uliftIntegralCohomologyIso n).inv a))
    ∀ (p q n : ℕ) (h : p + q = n) (a : X.integralCohomology p) (b : X.integralCohomology q),
      f n (X.integralCup p q n h a b) =
        X.singularCup k (λ_ _).inv (λ_ _).hom p q n h (f p a) (f q b) := by
  intro H f p q n h a b
  subst n
  let e (d : ℕ) := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.up ℕ) d).mapIso (singularCochainULiftIso ℤ X).1
  have he (d : ℕ) (c : X.integralCohomology d) :
      (X.uliftIntegralCohomologyIso d).inv c = (e d).inv (X.integralCohomologyEquiv d c) := by
    have t := uliftIntegralCohomologyIso_eq_cochainULiftIso X d
      ((X.uliftIntegralCohomologyIso d).inv c)
    rw [Iso.inv_hom_id_apply] at t
    rw [t]
    exact ((e d).hom_inv_id_apply _).symm
  unfold f
  rw [he, he, he, X.integralCohomologyEquiv_integralCup]
  exact singularCoefficientChange_cup X (Int.castRingHom k) p q
    (X.integralCohomologyEquiv p a) (X.integralCohomologyEquiv q b)

attribute [instance] CategoryTheory.Linear.preadditiveIntLinear

end HodgeAtoms
