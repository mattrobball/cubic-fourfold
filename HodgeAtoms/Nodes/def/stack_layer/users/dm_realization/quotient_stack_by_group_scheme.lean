module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.iso_comma_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.isom_to_base_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.isom_to_base_qs
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.is_artin_diag
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.is_artin_atlas
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.is_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# The quotient stack `[P/G]` over a base scheme: algebraic, qcqs diagonal, finite type

For a group scheme `G` over a scheme `S` (affine and smooth over `S`) acting on a scheme `P` over
`S`, the quotient stack `[P/G]` is born over `S` (`quotientSlice G P`, a groupoid-valued fppf
stack on `Sch/S`) and is a stack over `S` through `StackOver.ofSlice`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

/-- (ii) `[P/G]` is an algebraic stack (its maps from schemes are representable by algebraic
spaces and it has a smooth atlas). -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.is_artin"]
theorem quotientStackByGroupScheme_isArtin (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P] :
    IsAlgebraicStack (StackOver.ofSlice (quotientSlice G P)
      (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
      (quotientSlice_isStack G P)).X :=
  ⟨quotientStackByGroupScheme_isArtin_diag G P, quotientStackByGroupScheme_isArtin_atlas G P⟩

/-- (ii') If `S` is quasi-separated and `P` is quasi-separated over `S`, the diagonal of `[P/G]`
is quasi-compact and quasi-separated in the affine-tested sense of `dmFiniteTypeProperStacks`. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.qcqs_diagonal"]
theorem quotientStackByGroupScheme_qcqsDiagonal (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P]
    [QuasiSeparatedSpace S] [QuasiSeparated P.hom] :
    dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (StackOver.ofSlice (quotientSlice G P)
        (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
        (quotientSlice_isStack G P)).X := by
  intro T a b
  let X := (StackOver.ofSlice (quotientSlice G P)
    (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
    (quotientSlice_isStack G P)).X
  let R : SpaceRep a b := Classical.choice
    (quotientStackByGroupScheme_isoCommaRep X (quotientStackByGroupScheme_isArtin G P) T a b)
  refine ⟨R, ?_, ?_⟩
  · -- quasi-compactness of the projection `Isom_T(a, b) ⟶ h_T`
    exact quotientStackByGroupScheme_isomToBase_qc G P T a b R
  · -- quasi-separatedness of the projection `Isom_T(a, b) ⟶ h_T`
    exact quotientStackByGroupScheme_isomToBase_qs G P T a b R

/-- (iii) If `P` is of finite type over `S` (locally of finite type and quasi-compact), then
`[P/G]` is of finite type over `S`. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type"]
theorem quotientStackByGroupScheme_finiteType (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] :
    dmFiniteTypeProperStacks.IsFiniteTypeStack
      (StackOver.ofSlice (quotientSlice G P)
        (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
        (quotientSlice_isStack G P)) := by
  refine (StackOver.IsFiniteType.iff_hasFiniteTypeAtlas _).mpr
    ⟨quotientStackByGroupScheme_isArtin G P, ?_⟩
  obtain ⟨A, -, hA⟩ := quotientStackByGroupScheme_finiteTypeAtlas G P
  exact ⟨A, hA⟩

end HodgeAtoms.Stack
