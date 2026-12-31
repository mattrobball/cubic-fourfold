module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeAtoms.IntegralKronecker
theorem integralHomologyMap_def {X Y : TopCat} (n : ℕ) (f : X ⟶ Y) :
    integralHomologyMap n f = (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).map f).hom := by rfl
theorem integralHomologyMap_apply {X Y : TopCat} (n : ℕ) (f : X ⟶ Y) (z : IntegralSingularHomology n X) :
    integralHomologyMap n f z = (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).map f).hom z := by rfl
end HodgeAtoms.IntegralKronecker
