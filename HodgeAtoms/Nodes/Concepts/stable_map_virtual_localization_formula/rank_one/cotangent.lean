module

public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_atlas_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas

/-!
# Cotangent presentations over a base scheme
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A Deligne–Mumford stack over a scheme has a cotangent presentation. -/
theorem nonempty_relativeDmCotangentPresentation {S : Scheme.{0}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) : Nonempty (RelativeDmCotangentPresentation X.toBase) := by
  obtain ⟨U, v, hv, hs⟩ := hX.exists_etale_atlas
  have hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
  obtain ⟨a⟩ := hS.nonempty_smoothAtlas
  exact ⟨RelativeDmCotangentPresentation.ofEtaleAtlas hS a v hv hs⟩

end HodgeAtoms
