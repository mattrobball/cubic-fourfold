module

public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_atlas_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The morphism on an action product admits a cotangent presentation as soon
as the source is Deligne–Mumford and the target is algebraic. -/
theorem bigJFixed_product_presentation {X Y : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsAlgebraicStack Y) :
    Nonempty (RelativeDmCotangentPresentation f) := by
  obtain ⟨U, v, hv, hs⟩ := hX.exists_etale_atlas
  obtain ⟨a⟩ := hY.nonempty_smoothAtlas
  exact ⟨RelativeDmCotangentPresentation.ofEtaleAtlas hY a v hv hs⟩

end HodgeAtoms
