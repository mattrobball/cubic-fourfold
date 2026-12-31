module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {C M : StackOver S}
variable {π : StackInGroupoids.Hom C.X M.X}
variable {actC : DmStackGroupAction (G := G) C.X C.toBase}
variable {actM : DmStackGroupAction (G := G) M.X M.toBase}
variable (m : EquivariantDmStackMorphism C.X M.X C.toBase M.toBase π actC actM)

/-- The projection square of an equivariant morphism is 2-Cartesian, with its own cell. -/
private theorem exists_projection_square :
    ∃ sq : TwoCartesianSquareAt π (groupSchemeActionProjectionPseudofunctor G M)
      (groupSchemeActionProjectionPseudofunctor G C) m.onProduct,
      cartesianSquareCell sq = @eqToIso _
        (Pseudofunctor.StrongTrans.homCategory (F := (groupSchemeActionProduct G C).X.toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor)) _ _ m.onProduct_snd.symm :=
  exists_squareAt_of_outer (A := (groupSchemeActionProduct G C).X)
    (B := (groupSchemeActionProduct G M).X) _ _ _ _ _ _ _
    (isTwoCartesian_groupSchemeActionProjection (G := G) (X := M.X) (toBaseX := M.toBase))
    _ m.onProduct_fst _ m.overBase
    (isTwoCartesian_groupSchemeActionProjection (G := G) (X := C.X) (toBaseX := C.toBase)) _

/-- The action square of an equivariant morphism is 2-Cartesian, with its own cell. -/
private theorem exists_action_square :
    ∃ sq : TwoCartesianSquareAt π actM.smul actC.smul m.onProduct,
      cartesianSquareCell sq = @eqToIso _
        (Pseudofunctor.StrongTrans.homCategory (F := (groupSchemeActionProduct G C).X.toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor)) _ _ m.smul_hom :=
  exists_squareAt_of_outer (A := (groupSchemeActionProduct G C).X)
    (B := (groupSchemeActionProduct G M).X) _ _ _ _ _ _ _
    (isTwoCartesian_groupSchemeAction (G := G) actM)
    _ m.onProduct_fst _ m.overBase (isTwoCartesian_groupSchemeAction (G := G) actC) _

/-- The product morphism supplies both Cartesian squares with their actual
commutativity cells. -/
@[blueprint "dm_action_cartesian_squares_exist"]
theorem dmActionCartesianSquaresExist : Nonempty (DmActionCartesianSquares m) := by
  refine (exists_projection_square m).elim fun sq₁ h₁ => ?_
  exact (exists_action_square m).elim fun sq₂ h₂ => ⟨⟨sq₁, sq₂, h₁, h₂⟩⟩

end HodgeAtoms
