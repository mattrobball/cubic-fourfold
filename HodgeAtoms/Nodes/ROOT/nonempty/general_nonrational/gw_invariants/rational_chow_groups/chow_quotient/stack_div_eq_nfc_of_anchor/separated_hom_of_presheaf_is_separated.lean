module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The diagonal of a representable separated morphism into a scheme is a
representable closed immersion. -/
@[blueprint "stack_separated_hom_of_presheaf_is_separated"]
theorem isSeparatedHom_of_presheaf_isSeparated {Z : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : Z ⟶ yoneda.obj T) (hq : MorphismProperty.presheaf @IsSeparated q) :
    IsSeparatedHom q := by
  let b := 𝟙 (yoneda.obj T)
  let f := hq.rep.snd b
  have hf : IsSeparated f := hq.property_snd b
  have ht : IsIso (hq.rep.fst b) := (hq.rep.isPullback b).isIso_fst_of_isIso
  have hw : hq.rep.fst b ≫ q = yoneda.map f := by
    simpa only [b, Category.comp_id] using hq.rep.w b
  let P := MorphismProperty.presheaf @IsClosedImmersion.{u}
  have : P.RespectsIso :=
    MorphismProperty.relative_respectsIso (P := @IsClosedImmersion.{u}) (F := yoneda)
  apply (isSeparatedHom_iff q).2
  change P.diagonal q
  rw [← P.diagonal.cancel_left_of_respectsIso (hq.rep.fst b) q, hw,
    MorphismProperty.diagonal_iff]
  have hd : yoneda.map (pullback.diagonal f) ≫ pullbackComparison yoneda f f =
      pullback.diagonal (yoneda.map f) := by
    apply pullback.hom_ext <;> simp [← Functor.map_comp]
  rw [← hd, P.cancel_right_of_respectsIso]
  exact MorphismProperty.relative_map (P := @IsClosedImmersion.{u})
    (F := yoneda) (f := pullback.diagonal f) (by infer_instance)

end HodgeAtoms.Stack
