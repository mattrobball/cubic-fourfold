module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

@[expose] public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms.IntegralKronecker

set_option backward.isDefEq.respectTransparency false in
/-- The project's integral pairing is Tau Ceti's Kronecker map read with the default `ℤ`-linear
structure on `ModuleCat ℤ`: any two `ℤ`-linear structures on that category coincide. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker"]
theorem pairing_eq_singularKronecker (X : TopCat.{0}) (n : ℕ) (a : Cohomology ℤ X n)
    (z : IntegralSingularHomology n X) :
    (X.integralKronecker n
      ((X.integralCohomologyEquiv n).symm ((HodgeAtoms.cochainModelComparison ℤ X n).hom a)))
      (homologyComparison X n z) =
      (X.singularKronecker ℤ n ((HodgeAtoms.cochainModelComparison ℤ X n).hom a)).hom
        (homologyComparison X n z) := by
  rw [TopCat.integralKronecker_integralCohomologyEquiv_symm]
  have hlin : ∀ i j : Linear ℤ (ModuleCat.{0} ℤ), i = j := by
    rintro ⟨mi, _, _⟩ ⟨mj, _, _⟩
    have : mi = mj := by
      funext A B
      exact Subsingleton.elim _ _
    subst this
    rfl
  have key : ∀ (i j : Linear ℤ (ModuleCat.{0} ℤ))
      (α : letI := i; X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
      (β : letI := j; X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n),
      HEq α β → ∀ w : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj X,
      (letI := i; (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ)
        ℤ n α).hom w) =
      (letI := j; (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ)
        ℤ n β).hom w) := by
    intro i j α β h w
    obtain rfl := hlin i j
    obtain rfl := eq_of_heq h
    rfl
  exact key ModuleCat.Algebra.instLinear Linear.preadditiveIntLinear
    ((HodgeAtoms.cochainModelComparison ℤ X n).hom a)
    ((HodgeAtoms.cochainModelComparison ℤ X n).hom a) HEq.rfl (homologyComparison X n z)

end HodgeAtoms.IntegralKronecker
