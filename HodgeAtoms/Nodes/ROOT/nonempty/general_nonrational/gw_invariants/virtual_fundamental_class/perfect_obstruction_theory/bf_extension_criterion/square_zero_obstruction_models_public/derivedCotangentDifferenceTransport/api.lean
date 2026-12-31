module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedCotangentDifferenceTransport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedCotangentDifferenceTransport

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Unfolding equation for `derivedCotangentDifferenceTransport`. -/
theorem derivedCotangentDifferenceTransport_def
    {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]
    (K KΔ : DerivedCategory M)
    (hK : K.IsLE 0) (hΔ : KΔ.IsLE (-1))
    (e : (DerivedCategory.homologyFunctor M 0).obj K ≅
      (DerivedCategory.homologyFunctor M (-1)).obj KΔ)
    (J : M)
    (α : KΔ ⟶ ((DerivedCategory.singleFunctor M 0).obj J)⟦(1 : ℤ)⟧) :
    derivedCotangentDifferenceTransport K KΔ hK hΔ e J α =
      (homologyToSingleAddEquiv K 0 hK J).symm
        (e.hom ≫ homologyToSingleAddEquiv KΔ (-1) hΔ J
          (α ≫ ((DerivedCategory.singleFunctors M).shiftIso 1 (-1) 0 (by simp)).hom.app J)) := by
  rfl

end HodgeAtoms.Stack
