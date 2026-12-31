module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The commutativity cell of the square repackaged from `sq` is
`cartesianSquareCell sq`. -/
theorem cartesianSquareCell_eq {B : Type u} [Category.{v} B]
    {X S Y T : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v₁, u₁}}
    {f : X ⟶ S} {a : T ⟶ S} {k : Y ⟶ X} {p : Y ⟶ T}
    (sq : Square[Y; k, p; f, a]) :
    (TwoCartesianSquareAt.mk sq.square sq.apex_eq sq.fst_heq sq.snd_heq).comm =
      cartesianSquareCell sq := by
  have h : TwoCartesianSquareAt.mk sq.square sq.apex_eq sq.fst_heq sq.snd_heq = sq := rfl
  exact congrArg TwoCartesianSquareAt.comm h

/-- The cell `cartesianSquareCell sq` is the commutativity cell of `sq`. -/
theorem cartesianSquareCell_eq_comm {B : Type u} [Category.{v} B]
    {X S Y T : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v₁, u₁}}
    {f : X ⟶ S} {a : T ⟶ S} {k : Y ⟶ X} {p : Y ⟶ T}
    (sq : Square[Y; k, p; f, a]) :
    cartesianSquareCell sq = sq.comm := by
  rfl

end HodgeAtoms
