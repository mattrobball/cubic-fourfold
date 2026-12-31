module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- The domain loop equation evaluated on each fibre. -/
theorem bigJFixed_domain_loop_iff {M B Z Q D : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
    (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q) :
    bigJFixed_domain_loop p pr act u j τ ep ea q γ c η ↔
    ∀ V x, F(p,V).map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫
      F(γ,V).map (cellAt η.hom V x) = cellAt u.hom V (F(j,V).obj x) ≫
      F(p,V).map (cellAt ea.hom V x) ≫ cellAt c.hom V x := Iff.rfl

end HodgeAtoms.Stack
