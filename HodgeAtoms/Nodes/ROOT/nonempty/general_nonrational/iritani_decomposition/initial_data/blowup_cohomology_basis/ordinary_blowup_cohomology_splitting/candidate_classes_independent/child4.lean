module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace HodgeAtoms

/-- Alexander–Whitney cap product of one complex singular cohomology class, with
regular coefficient object `ModuleCat.of ℂ ℂ`, against complex singular homology
of degree `p + q`. This is Tau Ceti's `TopCat.singularCap` at those coefficients. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child4"]
def complexCoefficientCap
    (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (alpha : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p) :
    ((singularHomologyFunctor (ModuleCat ℂ) n).obj (ModuleCat.of ℂ ℂ)).obj X ⟶
      ((singularHomologyFunctor (ModuleCat ℂ) q).obj (ModuleCat.of ℂ ℂ)).obj X :=
  X.singularCap (C := ModuleCat ℂ) (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
      (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ) ℂ
      ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
      p q n h alpha

end HodgeAtoms
