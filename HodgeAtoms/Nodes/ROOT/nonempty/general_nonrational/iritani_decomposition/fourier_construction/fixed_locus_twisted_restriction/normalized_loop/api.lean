module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_loop
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_loop

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- Read the unit test and compare a loop in any presentation. -/
theorem bigJFixed_normalized_loop_iff {M B Z Q W : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
    (w : W ⟶ Q) (l : τ ≫ p ≅ τ ≫ p) :
    bigJFixed_normalized_loop p pr act u j τ ep ea w l ↔
    whiskerLeftIso w l = Iso.refl _ ∧
    ∀ {D : SchPseudofunctor.{0}} (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q),
      bigJFixed_domain_loop p pr act u j τ ep ea q γ c η ↔
        c ≪≫ whiskerRightIso η γ = l ≪≫ c := Iff.rfl

end HodgeAtoms.Stack
