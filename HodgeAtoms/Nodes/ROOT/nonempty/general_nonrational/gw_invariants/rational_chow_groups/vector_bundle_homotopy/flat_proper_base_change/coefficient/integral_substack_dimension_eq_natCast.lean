module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.atlas_dim_le
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The dimension of an integral closed substack of a finite-type stack over
a field is a natural number: an affine etale atlas of finite type over the
field has finite dimension by the atlas dimension bound, and the stored
dimension agrees with the atlas dimension. Step of
`flat_proper_atlas_fibre_generic_point`. -/
@[blueprint "integral_substack_dimension_eq_natCast"]
theorem integralClosedSubstack_dimension_eq_natCast {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))} (W : IntegralClosedSubstack S) :
    ∃ d : ℕ, W.dimension = (d : WithBot ℕ∞) := by
  have hW : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S) :=
    closedSubstack_inherits_stack_properties S W
  have hpt : Nonempty (StackPoints W.W.toStack) := by
    let _ := dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    exact W.irreducible.toNonempty
  have hgeo : Nonempty (GeometricPoint W.W.toStack) := by
    by_contra hNo
    exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hNo).false hpt.some
  obtain ⟨U, p, _hUaff, _hUft, het, hsurj, _hd0, hdimle⟩ :=
    exists_affine_etale_atlas_krullDim_le (W.W.toStackOver S) hW hgeo
  have hdimU : topologicalKrullDim U.left = W.dimension :=
    W.dimension_eq_atlas U.left p.left het hsurj
  have hneTop : W.dimension ≠ ⊤ :=
    ne_top_of_le_ne_top
      (fun h => ENat.natCast_ne_top _ (WithBot.coe_eq_coe.mp h))
      (hdimU.symm ▸ hdimle)
  have hneBot : W.dimension ≠ ⊥ := by
    obtain ⟨⟨K', t⟩⟩ := hgeo
    obtain ⟨R, π, hπ⟩ := hsurj.2.2 (Spec (CommRingCat.of K')) t
    have hK : Nonempty (Spec (CommRingCat.of K')) :=
      inferInstanceAs (Nonempty (PrimeSpectrum K'))
    obtain ⟨v, -⟩ := hπ.surj hK.some
    let r := (R.equiv (Opposite.op π.U)).obj
      ⟨⟨π.a.app (Opposite.op π.U) (CategoryTheory.CategoryStruct.id π.U)⟩⟩
    let g : π.U ⟶ U.left := r.fst.down.as
    have hU : Nonempty U.left := ⟨g v⟩
    rw [← hdimU]
    intro h
    obtain ⟨x⟩ := hU
    exact (Order.krullDim_eq_bot_iff.mp h).false
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  cases hd : W.dimension with
  | bot => exact absurd hd hneBot
  | coe d =>
    cases d with
    | top => exact (hneTop (by simp [hd])).elim
    | coe n => exact ⟨n, by simp⟩

end HodgeAtoms.Stack
