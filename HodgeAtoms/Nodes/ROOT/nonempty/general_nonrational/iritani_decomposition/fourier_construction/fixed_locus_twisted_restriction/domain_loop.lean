module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- The fixing isomorphism induces the specified loop on the marked domain under the given comparison. -/
def bigJFixed_domain_loop {M B Z Q D : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
    (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q) : Prop :=
  ∀ V x, F(p,V).map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫
    F(γ,V).map (cellAt η.hom V x) = cellAt u.hom V (F(j,V).obj x) ≫
    F(p,V).map (cellAt ea.hom V x) ≫ cellAt c.hom V x

end HodgeAtoms.Stack
