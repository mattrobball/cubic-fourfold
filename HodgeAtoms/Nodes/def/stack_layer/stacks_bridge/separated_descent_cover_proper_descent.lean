module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_proper_descent_separated
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_proper_descent_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_proper_descent_universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_proper_descent_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- Properness of a morphism onto a representable presheaf descends along an étale surjective
base change (Stacks, Tags 041V and 03KG), when the source presheaf has representable diagonal:
each clause of properness descends separately. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.proper_descent"]
theorem isProperHom_of_pullback_snd_etale_surjective {F : SchemePresheaf.{u}}
    {T T' : Scheme.{u}} (hF : RepresentableDiagonal F)
    {q : F ⟶ yoneda.obj T} (e : T' ⟶ T) (he : Etale e) (hes : Surjective e)
    (h : IsProperHom (pullback.snd q (yoneda.map e))) : IsProperHom q := by
  rw [isProperHom_iff] at h ⊢
  obtain ⟨hsep, ⟨hqc, hlft⟩, huc⟩ := h
  exact ⟨isSeparatedHom_of_pullback_snd_etale_surjective hF e he hes hsep,
    ⟨isQuasiCompactHom_of_pullback_snd_etale_surjective e he hes hqc,
      holdsViaSome_locallyOfFiniteType_of_pullback_snd_etale_surjective e he hes hlft⟩,
    isUniversallyClosedHom_of_pullback_snd_etale_surjective e he hes huc⟩

end HodgeAtoms.Stack
