module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence

/-!
# Functors of total categories which are equivalences

Precomposition with an equivalence of base categories, and a strong transformation which is an
equivalence on every fibre, induce equivalences of the total categories.
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Precomposition of a pseudofunctor with an equivalence of base categories induces an equivalence
of total categories. -/
@[blueprint "cogrothendieck_precomp_is_equivalence"]
theorem coGrothendieckPrecomp_isEquivalence {C D : Type*} [Category* C] [Category* D] (K : C ⥤ D)
    [K.IsEquivalence] (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) :
    (coGrothendieckPrecomp K P).IsEquivalence where
  faithful := by
    refine ⟨fun {x y} f g h => ?_⟩
    rw [coGrothendieckPrecomp_map, coGrothendieckPrecomp_map] at h
    obtain ⟨fb, ff⟩ := f
    obtain ⟨gb, gf⟩ := g
    obtain rfl : fb = gb :=
      K.map_injective (congrArg Pseudofunctor.CoGrothendieck.Hom.base h)
    cases h
    rfl
  full := by
    refine ⟨fun {x y} g => ?_⟩
    obtain ⟨gb, gf⟩ := g
    obtain ⟨b, rfl⟩ := K.map_surjective gb
    exact ⟨⟨b, gf⟩, coGrothendieckPrecomp_map _ _ _⟩
  essSurj := by
    refine ⟨fun z => ⟨⟨K.objPreimage z.base,
      (P.map (K.objObjPreimageIso z.base).hom.op.toLoc).toFunctor.obj z.fiber⟩, ?_⟩⟩
    let f : (⟨K.obj (K.objPreimage z.base),
        (P.map (K.objObjPreimageIso z.base).hom.op.toLoc).toFunctor.obj z.fiber⟩ :
          P.CoGrothendieck) ⟶ z :=
      ⟨(K.objObjPreimageIso z.base).hom, 𝟙 _⟩
    have : IsIso f.base := inferInstanceAs (IsIso (K.objObjPreimageIso z.base).hom)
    have : IsIso f.fiber := inferInstanceAs (IsIso (𝟙 _))
    have : IsIso f := coGrothendieck_hom_isIso_of_components f
    exact ⟨eqToIso (coGrothendieckPrecomp_obj _ _ _) ≪≫ asIso f⟩

/-- A strong transformation which is an equivalence on every fibre induces an equivalence of total
categories. -/
@[blueprint "cogrothendieck_map_is_equivalence"]
theorem coGrothendieckMap_isEquivalence {C : Type*} [Category* C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (α : F ⟶ G)
    (hα : ∀ a, (α.app a).toFunctor.IsEquivalence) :
    (Pseudofunctor.CoGrothendieck.map α).IsEquivalence where
  faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.faithful_map α
    fun a => (hα a).faithful
  full := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.full_map α
    (fun a => (hα a).full) fun a => (hα a).faithful
  essSurj := ⟨fun z => by
    have := (hα ⟨op z.base⟩).essSurj
    exact ⟨⟨z.base, (α.app ⟨op z.base⟩).toFunctor.objPreimage z.fiber⟩,
      ⟨(Pseudofunctor.CoGrothendieck.ι G z.base).mapIso
        ((α.app ⟨op z.base⟩).toFunctor.objObjPreimageIso z.fiber)⟩⟩⟩

end HodgeAtoms.Stack
