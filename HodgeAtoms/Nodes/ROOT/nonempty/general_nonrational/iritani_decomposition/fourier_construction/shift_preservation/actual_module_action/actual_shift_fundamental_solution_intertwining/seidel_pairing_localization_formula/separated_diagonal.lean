module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal_has_separated_unramified_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.scheme_base_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The diagonal condition used in stabilization follows from separatedness and
the Deligne–Mumford condition on the source. -/
@[blueprint "HodgeAtoms.Stack.isSeparatedDMFiniteType_diagonal"]
theorem isSeparatedDMFiniteType_diagonal {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X) (hs : dmFiniteTypeProperStacks.IsSeparatedStack X) :
    HasSeparatedUnramifiedDiagonal X.toBase := by
  have hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
  refine hasSeparatedUnramifiedDiagonal_of_isom hX.isAlgebraicStack hS X.toBase ?_ ?_
  · rintro T a b ⟨e⟩ P
    have he := schemeStack_hom_eq_of_iso e
    have hstr := congrArg (fun f : (schemeStack T).toSchPseudofunctor ⟶
        (schemeStack S).toSchPseudofunctor =>
      pt (yoneda.obj S) ((f.app ⟨op T⟩).toFunctor.obj
        (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) he
    have hp := ((dmFiniteTypeProperStacks_isSeparated_iff X).mp hs).2 T a b hstr P
    obtain ⟨π, hu, hf⟩ := unramified_diagonal_of_dm X.X hX T a b P
    exact ⟨((isProperHom_iff _).mp hp).1, (holdsViaSome_iff_exists _).mpr
      ⟨π, { toLocallyOfFiniteType := hf, toFormallyUnramified := hu }⟩⟩
  · rintro T a b ⟨e⟩ P
    let p : StackInGroupoids.Hom (schemeStack S) (schemeStack S) :=
      𝟙 (schemeStack S).toSchPseudofunctor
    exact isSeparatedHom_isomToBase_of_hasSeparatedUnramifiedDiagonal p
      (hasSeparatedUnramifiedDiagonal_schemeStack p hS) (a ≫ X.toBase) (b ≫ X.toBase)
      (congrArg (fun f => Pseudofunctor.StrongTrans.vcomp f p) (schemeStack_hom_eq_of_iso e)) P

end HodgeAtoms.Stack
