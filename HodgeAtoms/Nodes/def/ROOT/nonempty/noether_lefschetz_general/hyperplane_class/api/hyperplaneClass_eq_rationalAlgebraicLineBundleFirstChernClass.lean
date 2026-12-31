module
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public section

open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The hyperplane class is the rational algebraic first Chern class of the pulled-back Serre twist. -/
theorem hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
    (X : Over (Spec (.of ℂ))) [Smooth X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] {n : ℕ}
    (i : X ⟶ (standardProjectiveO1 n).1) [IsClosedImmersion i.left] :
    hyperplaneClass X i =
      rationalAlgebraicLineBundleFirstChernClass X
        (by
          haveI : IsProper (standardProjectiveO1 n).1.hom := by
            change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule
              (Fin (n + 1)) ℂ))
            rw [Proj.toSpecCoeff_def]
            exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ))
          haveI : IsProper X.hom := by
            rw [← Over.w i]
            infer_instance
          have hSeparated : X.left.IsSeparated := by
            rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from X.hom]
            infer_instance
          exact hSeparated)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          (standardProjectiveO1 n).2) := by
  rfl

end HodgeAtoms
