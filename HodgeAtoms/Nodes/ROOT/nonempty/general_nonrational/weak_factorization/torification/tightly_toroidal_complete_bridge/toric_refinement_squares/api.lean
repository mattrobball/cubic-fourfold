module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_refinement_squares
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_refinement_squares

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- The action map of the componentwise action on a pullback is the lift of the
componentwise actions. -/
theorem modObj_pullback_lift_sqP_smul {G X0 X1 X2 P : Over 𝐒} [GrpObj G] [ModObj G X0]
    [ModObj G X1] [ModObj G X2] {t1 : X1 ⟶ X0} {t2 : X2 ⟶ X0} [IsModHom G t1]
    [IsModHom G t2] {fstP : P ⟶ X1} {sndP : P ⟶ X2} (sqP : IsPullback fstP sndP t1 t2)
    (hcomm : ((G ◁ fstP) ≫ γ[G, X1]) ≫ t1 = ((G ◁ sndP) ≫ γ[G, X2]) ≫ t2) :
    (modObj_pullback_lift_sqP sqP hcomm).smul =
      sqP.lift ((G ◁ fstP) ≫ γ[G, X1]) ((G ◁ sndP) ≫ γ[G, X2]) hcomm := by
  rfl

end HodgeAtoms


