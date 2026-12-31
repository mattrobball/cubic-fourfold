module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.separated_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.quasi_comp_of_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.universally_closed_comp_of_pullbacks

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A closed subspace of an algebraic space proper over a scheme is proper over that scheme. -/
@[blueprint "proper_space_hom_comp_closed_immersion"]
theorem isProperHom_comp_closedImmersion {X Y : SchemePresheaf.{u}} {T : Scheme.{u}}
    (i : X ⟶ Y) (q : Y ⟶ yoneda.obj T)
    (hX : IsAlgebraicSpace X) (hY : IsAlgebraicSpace Y)
    (hi : MorphismProperty.presheaf @IsClosedImmersion i) (hq : IsProperHom q) :
    IsProperHom (i ≫ q) := by
  classical
  obtain ⟨hs, ⟨hc, π, hπ⟩, hu⟩ := (isProperHom_iff q).mp hq
  have test (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ Y) :
      IsProperHom (yoneda.map (hi.rep.snd z)) := by
    letI : IsClosedImmersion (hi.rep.snd z) := hi.property_snd z
    exact ((scheme_agreement (hi.rep.snd z)).2.2.2.2.2.2.2.2).2 inferInstance
  refine (isProperHom_iff _).mpr ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · apply isSeparatedHom_comp_of_pullbacks i q _ hs
    intro Z z
    exact ⟨_, hi.rep.fst z, _, hi.rep.isPullback z, ((isProperHom_iff _).mp (test Z z)).1⟩
  · apply isQuasiCompactHom_comp_of_pullbacks i q hX hY hc
    intro Z z
    exact ⟨_, hi.rep.fst z, _, hi.rep.isPullback z, ((isProperHom_iff _).mp (test Z z)).2.1.1⟩
  · let k := hi.rep.fst π.a
    have H := (hi.rep.isPullback π.a).flip
    have he := (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale).of_isPullback
      H π.isEtaleAtlas.etale
    have hsurj :=
      (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective).of_isPullback
        H π.isEtaleAtlas.surjective
    refine ⟨⟨hi.rep.pullback π.a, k, he, hsurj⟩, ?_⟩
    letI : IsClosedImmersion (hi.rep.snd π.a) := hi.property_snd π.a
    letI : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)) := hπ
    change LocallyOfFiniteType (yoneda.preimage (hi.rep.fst π.a ≫ i ≫ q))
    rw [← Category.assoc, (hi.rep.isPullback π.a).w, Category.assoc,
      ← yoneda.map_preimage (π.a ≫ q), ← Functor.map_comp, Functor.preimage_map]
    infer_instance
  · apply isUniversallyClosedHom_comp_of_pullbacks i q hu
    intro Z z
    exact ⟨_, hi.rep.fst z, _, hi.rep.isPullback z, ((isProperHom_iff _).mp (test Z z)).2.2⟩

end HodgeAtoms.Stack
