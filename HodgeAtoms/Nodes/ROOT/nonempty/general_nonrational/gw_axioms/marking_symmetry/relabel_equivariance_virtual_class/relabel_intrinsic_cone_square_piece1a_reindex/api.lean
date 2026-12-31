module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex

/-!
# API for `markedCurveFamiliesReindex`

Equation lemmas exposing the body of `markedCurveFamiliesReindex` (its `app` and `toFunctor`),
so that files without `import all` can rewrite with them.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On each base object, the `app` of `markedCurveFamiliesReindex n σ` is the `Cat` morphism
underlying the fibre functor reindexing the markings by `σ`. -/
theorem markedCurveFamiliesReindex_app (n : ℕ) (σ : Equiv.Perm (Fin n))
    (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (markedCurveFamiliesReindex n σ).app a =
      (MarkedCurveSections.reindexFibreFunctor σ a.as.unop).toCatHom := by rfl

end HodgeAtoms.Stack
