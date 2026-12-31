module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify

public section

open CategoryTheory

namespace HodgeAtoms

/-- Evaluate rational-to-complex cohomology change via the two ULift comparisons and the
native coefficient-change morphism in degree `n`. -/
theorem rationalToComplexCohomology_apply
    (T : TopCat.{0}) (n : ℕ)
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) :
    rationalToComplexCohomology T n x =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ T).1).hom).hom x := by
  rw [rationalToComplexCohomology.eq_def, (rationalToComplexBettiCoefficients T).2.2.1 n]
  simp only [ModuleCat.comp_apply, Functor.mapIso_inv, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, ModuleCat.restrictScalars.map_apply]
  exact (AddMonoidHom.comp_apply _ _ _).trans (congrArg _ (AddMonoidHom.comp_apply _ _ _))

end HodgeAtoms
