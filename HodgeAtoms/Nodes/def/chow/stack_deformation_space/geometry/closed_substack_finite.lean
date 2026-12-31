module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.Concepts.piecewise_bf_closed_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of a separated Deligne–Mumford stack of finite type over a base is again a
separated Deligne–Mumford stack of finite type. -/
@[blueprint "closed_substack_separated_dm_finite_type"]
theorem isSeparatedDMFiniteType_closedSubstack {B : Scheme.{u}} (X : StackOver B)
    (hX : IsSeparatedDMFiniteType X) (W : ClosedSubstack X.X) :
    IsSeparatedDMFiniteType (W.toStackOver X) := by
  have := W.isClosedUnderIsomorphisms
  have := W.isClosedUnderMapObj
  obtain ⟨V, p, hpE, hpS⟩ := hX.1.exists_etale_atlas
  obtain ⟨U, j, b, -, -, hbE, hbS⟩ := ClosedSubstack.exists_etale_atlas_of_atlas W p hpE hpS
  obtain ⟨hdiag, hsep⟩ :=
    IntegralSubstack.fullSubstack_diag_and_separated W.objects W.isStack hX.2.1
  have hAlg : IsAlgebraicStack W.toStack :=
    ⟨hdiag, ⟨{
      U := U
      map := b
      isSmooth := ⟨hbE.1, hbE.2.1, fun T t => by
        obtain ⟨R, π, hπ⟩ := hbE.2.2 T t
        exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
      isSurjective := hbS }⟩⟩
  have hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.toStackOver X) := hsep hAlg
  exact ⟨⟨hAlg, U, b, hbE, hbS⟩, hSep,
    closedSubstackToStackOver_isFiniteType X hX.2.2 W hSep⟩

end HodgeAtoms.Stack
