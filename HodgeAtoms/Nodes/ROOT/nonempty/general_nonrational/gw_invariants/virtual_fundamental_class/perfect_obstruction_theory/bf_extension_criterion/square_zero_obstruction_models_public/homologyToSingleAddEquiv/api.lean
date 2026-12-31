module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The equivalence sends a map to its degree-`n` homology map followed by the
identification of the homology of a single-degree complex. -/
theorem homologyToSingleAddEquiv_apply {M : Type*} [Category* M] [Abelian M]
    [HasDerivedCategory M] (K : DerivedCategory M) (n : ℤ) (hK : K.IsLE n) (J : M)
    (f : K ⟶ (DerivedCategory.singleFunctor M n).obj J) :
    homologyToSingleAddEquiv K n hK J f =
      (DerivedCategory.homologyFunctor M n).map f ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso M n).hom.app J := by
  rfl

end HodgeAtoms.Stack
