module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- A morphism from a presheaf of sets on schemes to a representable presheaf that is an
open immersion in the presheaf sense (it has a scheme representative open immersion over
the target scheme) is locally of finite type in the presheaf sense and separated. -/
@[blueprint "stack_open_immersion_presheaf_lft_separated"]
theorem stackOpenImmersionPresheafLftSeparated {Z : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : Z ⟶ yoneda.obj T)
    (hq : ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
      IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) :
    MorphismProperty.presheaf @LocallyOfFiniteType q ∧ IsSeparatedHom q := by
  obtain ⟨U, e, hf⟩ := hq
  let f := yoneda.preimage (e.inv ≫ q)
  have he : yoneda.map f = e.inv ≫ q := yoneda.map_preimage _
  have hft : MorphismProperty.presheaf @LocallyOfFiniteType (e.inv ≫ q) := by
    rw [← he]
    exact MorphismProperty.relative_map (P := @LocallyOfFiniteType.{u}) (F := yoneda)
      (f := f) (by infer_instance)
  have hsep : MorphismProperty.presheaf @IsSeparated (e.inv ≫ q) := by
    rw [← he]
    exact MorphismProperty.relative_map (P := @IsSeparated.{u}) (F := yoneda)
      (f := f) (by infer_instance)
  have : MorphismProperty.RespectsIso (MorphismProperty.presheaf @LocallyOfFiniteType.{u}) :=
    MorphismProperty.relative_respectsIso (P := @LocallyOfFiniteType.{u}) (F := yoneda)
  have : MorphismProperty.RespectsIso (MorphismProperty.presheaf @IsSeparated.{u}) :=
    MorphismProperty.relative_respectsIso (P := @IsSeparated.{u}) (F := yoneda)
  exact ⟨((MorphismProperty.presheaf @LocallyOfFiniteType).cancel_left_of_respectsIso
      e.inv q).mp hft,
    isSeparatedHom_of_presheaf_isSeparated q
      (((MorphismProperty.presheaf @IsSeparated).cancel_left_of_respectsIso e.inv q).mp hsep)⟩

end HodgeAtoms.Stack
