module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- A morphism from a presheaf of sets on schemes to a representable presheaf that is
finite in the presheaf sense (it has a scheme representative finite over the target
scheme) is locally of finite type in the presheaf sense and separated. -/
@[blueprint "stack_finite_presheaf_lft_separated"]
theorem stackFinitePresheafLftSeparated {Z : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : Z ⟶ yoneda.obj T)
    (hq : MorphismProperty.presheaf @IsFinite q) :
    MorphismProperty.presheaf @LocallyOfFiniteType q ∧ IsSeparatedHom q := by
  have hft : (@IsFinite.{u} : MorphismProperty Scheme.{u}) ≤ @LocallyOfFiniteType := by
    intro X Y f hf
    infer_instance
  have hsep : (@IsFinite.{u} : MorphismProperty Scheme.{u}) ≤ @IsSeparated := by
    intro X Y f hf
    exact IsSeparated.of_isAffineHom f
  exact ⟨MorphismProperty.relative_monotone (F := yoneda) hft q hq,
    isSeparatedHom_of_presheaf_isSeparated q
      (MorphismProperty.relative_monotone (F := yoneda) hsep q hq)⟩

end HodgeAtoms.Stack
