module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.space_property_list.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.separated_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.quasi_comp_of_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.universally_closed_comp_of_pullbacks

/-! # A proper space over `Z` stays proper after composing with a proper morphism `Z ⟶ T` -/

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An algebraic space proper over `Z` is proper over `T` when `z : Z ⟶ T` is proper. -/
@[blueprint "proper_space_hom_comp_proper_scheme_map"]
theorem isProperHom_comp_yoneda_map {F : SchemePresheaf.{u}} {Z T : Scheme.{u}}
    (q : F ⟶ yoneda.obj Z) (z : Z ⟶ T) [IsProper z] (hF : IsAlgebraicSpace F)
    (hq : IsProperHom q) : IsProperHom (q ≫ yoneda.map z) := by
  classical
  obtain ⟨hs, ⟨hc, π, hπ⟩, hu⟩ := (isProperHom_iff q).mp hq
  have hz : IsProperHom (yoneda.map z) :=
    ((scheme_agreement z).2.2.2.2.2.2.2.2).2 inferInstance
  obtain ⟨hzs, ⟨hzc, _⟩, hzu⟩ := (isProperHom_iff _).mp hz
  have hP : IsSpaceProperty (IsProperHom.{u}) := by
    rw [isSpaceProperty_iff]
    simp
  have test (W : Scheme.{u}) (w : yoneda.obj W ⟶ yoneda.obj Z) :
      ∃ (P : SchemePresheaf.{u}) (k : P ⟶ F) (q' : P ⟶ yoneda.obj W),
        IsPullback k q' q w ∧ IsProperHom q' := by
    obtain ⟨w₀, rfl⟩ := yoneda.map_surjective w
    exact ⟨_, _, _, IsPullback.of_hasPullback q (yoneda.map w₀), space_base_change hP hq w₀⟩
  refine (isProperHom_iff _).mpr ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · apply isSeparatedHom_comp_of_pullbacks q (yoneda.map z) _ hzs
    intro W w
    obtain ⟨P, k, q', h, h'⟩ := test W w
    exact ⟨P, k, q', h, ((isProperHom_iff _).mp h').1⟩
  · apply isQuasiCompactHom_comp_of_pullbacks q (yoneda.map z) hF (IsAlgebraicSpace.yoneda_obj Z) hzc
    intro W w
    obtain ⟨P, k, q', h, h'⟩ := test W w
    exact ⟨P, k, q', h, ((isProperHom_iff _).mp h').2.1.1⟩
  · refine ⟨π, ?_⟩
    let : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)) := hπ
    change LocallyOfFiniteType (yoneda.preimage (π.a ≫ q ≫ yoneda.map z))
    rw [← Category.assoc, ← yoneda.map_preimage (π.a ≫ q), ← Functor.map_comp,
      Functor.preimage_map]
    infer_instance
  · apply isUniversallyClosedHom_comp_of_pullbacks q (yoneda.map z) hzu
    intro W w
    obtain ⟨P, k, q', h, h'⟩ := test W w
    exact ⟨P, k, q', h, ((isProperHom_iff _).mp h').2.2⟩

end HodgeAtoms.Stack
