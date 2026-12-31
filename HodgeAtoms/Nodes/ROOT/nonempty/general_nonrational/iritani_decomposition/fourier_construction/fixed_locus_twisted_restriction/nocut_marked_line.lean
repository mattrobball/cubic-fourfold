module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_line
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
local notation "PB" => stackFiniteLocallyFree_pullback

/-- Compare every marked line over the actual composite into the central
realization, retaining the over-category map in the pullback. -/
theorem bigJFixed_nocut_marked_line {S : Scheme.{0}} {M C D : StackOver S}
    (p : StackOver.Hom M C) (e : M = C) (hp : p = eqToHom (congrArg StackOver.toOver e))
    (inc : StackOver.Hom D C) {n : ℕ}
    (B : Fin n → StackFiniteLocallyFreeModule C.X) :
    let y : StackOver.Hom D M := inc ≫ eqToHom (congrArg StackOver.toOver e.symm)
    ∀ j, Nonempty ((PB inc.left (B j)).carrier ≅ (PB y.left (PB p.left (B j))).carrier) := by
  exact fun j => bigJFixed_nocut_line p e hp inc.left (B j)

end HodgeAtoms.Stack
