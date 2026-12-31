module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.factor_from_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The restriction of a chart to the inverse image of a representable open immersion factors
through that open immersion. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through"]
theorem chartRegularRep_openRestriction_factorThrough {Y Z : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom Y Z)
    (hφ : representableOpenImmersion Z.toSchPseudofunctor Y.toSchPseudofunctor φ)
    (f : dmFiniteTypeProperStacks.points Y → dmFiniteTypeProperStacks.points Z)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme Y T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Z T (t.vcomp φ) s)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Z) (O : U.Opens)
    (hO : (O : Set U) = {x | ∃ v, f v = dmFiniteTypeProperStacks.pointOfScheme Z U p x}) :
    ∃ tO : StackInGroupoids.Hom (schemeStack O.toScheme) Y,
      Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp φ)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp p)) := by
  have hpoints (x : O.toScheme) :
      ∃ v, f v = dmFiniteTypeProperStacks.pointOfScheme Z U p (O.ι.base x) := by
    have hx : (O.ι.base x) ∈ (O : Set U) := by
      exact x.property
    rw [hO] at hx
    exact hx
  obtain ⟨V, ι, η, hι, hη, hηι, hmod⟩ :=
    HodgeAtoms.Stack.representableOpenImmersion_pullback_representation p φ hφ
  have hsub (x : O.toScheme) : ∃ y : V, ι y = O.ι.base x :=
    chartRegularRep_openRestriction_factorThrough_pointLift φ f hf U V p ι η hη hηι
      (O.ι.base x) (hpoints x)
  obtain ⟨tO, hmodO⟩ :=
    chartRegularRep_openRestriction_factorThrough_factorFromPullback
      φ U p O V ι η hι hmod hsub
  rcases hmodO with ⟨hmodO⟩
  exact ⟨tO, ⟨hmodO.hom.as⟩⟩

end HodgeAtoms.Stack.IntegralSubstack
