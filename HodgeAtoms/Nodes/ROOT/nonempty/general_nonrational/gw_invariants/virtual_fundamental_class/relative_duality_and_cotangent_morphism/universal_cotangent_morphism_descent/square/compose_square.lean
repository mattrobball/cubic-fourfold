module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.square_mk.api
import HodgeAtoms.Nodes.def.chow.two_cartesian_square_paste_exact

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compose two presented Cartesian squares, keeping the two boundary
composites and the horizontal composite of the given commutativity cells. -/
theorem exists_cartesianSquareCell_hcomp
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    (s : TwoCartesianSquareAt f g k q)
    (t : TwoCartesianSquareAt q j i r) :
    ∃ outer : TwoCartesianSquareAt f (j.vcomp g) (i.vcomp k) r,
      (cartesianSquareCell outer).hom =
        Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
          (cartesianSquareCell s).hom (cartesianSquareCell t).hom := by
  obtain ⟨u, hu, hfst, hsnd, hcomm⟩ := twoCartesianSquare_paste_exact
    (A := Y) (A' := Z) (B := X) (C := T) (C' := W) (D := S)
    (top := k) (left := q) (right := f) (bottom := g) (mA := i) (left' := r) (mC := j)
    s.square s.apex_eq s.fst_heq s.snd_heq
    t.square t.apex_eq t.fst_heq t.snd_heq
    s.comm s.comm_heq.symm t.comm t.comm_heq.symm
  let outer : TwoCartesianSquareAt f (j.vcomp g) (i.vcomp k) r :=
    TwoCartesianSquareAt.mk u hu hfst hsnd
  refine ⟨outer, ?_⟩
  rw [cartesianSquareCell_eq_comm, cartesianSquareCell_eq_comm, cartesianSquareCell_eq_comm]
  have hc := outer.comm_heq
  dsimp only [outer] at hc
  rw [TwoCartesianSquareAt.square_mk] at hc
  have he := eq_of_heq (hc.trans hcomm)
  dsimp only [outer]
  rw [he]
  rfl

end HodgeAtoms.Stack

