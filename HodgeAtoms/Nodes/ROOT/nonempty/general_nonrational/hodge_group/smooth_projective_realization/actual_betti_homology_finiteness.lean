module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness_rawQ
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Rational singular homology of the actual analytic complex points of a smooth, proper,
projective complex scheme, with coefficients in `ULift ℚ`, is finite dimensional in every
degree. The native `ULift.moduleEquiv` identifies these coefficients with ordinary `ℚ`; this
statement retains the existing ULift-valued public API used by downstream coefficient
comparison. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness"]
theorem finiteDimensional_singularHomology_smoothProjectiveComplexPoint
    (X : Over (Spec ↧ℂ))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom] :
    ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj
            (TopCat.of (ComplexPoint X))).homology n) := by
  intro n
  let coeffIso : ModuleCat.of ℚ (ULift.{0} ℚ) ≅ ModuleCat.of ℚ ℚ :=
    (ULift.moduleEquiv (R := ℚ) (M := ℚ)).toModuleIso
  let chainIso :=
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).mapIso coeffIso).app
      (TopCat.of (ComplexPoint X))
  let homologyIso := HomologicalComplex.homologyMapIso chainIso n
  have hRaw : FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of (ComplexPoint X))).homology n) :=
    finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ X n
  exact @FiniteDimensional.of_injective ℚ _ _ _ _ _ _ _
    homologyIso.toLinearEquiv.toLinearMap homologyIso.toLinearEquiv.injective hRaw

end HodgeAtoms

end
