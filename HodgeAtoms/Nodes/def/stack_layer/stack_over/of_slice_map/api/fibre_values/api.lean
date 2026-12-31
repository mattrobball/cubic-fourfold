module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api

/-!
# Values of the fibre functor `sliceMapFib` and of `ofSliceMapComp`

The fibre functor `sliceMapFib α T` of the total functor induced by a strong transformation `α`
agrees with `Pseudofunctor.CoGrothendieck.map α` on objects and, up to the object
identifications, on morphisms; and the composite comparison `ofSliceMapComp` agrees with the
underlying total-category isomorphism `eSlice` on the underlying morphism of a fibre object.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

section SliceMapValues

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe w w' v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {S : C}
variable {G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

private lemma sliceMapFib_obj_valAux (α : G ⟶ H) (T : C) (a : (totalProj G).Fiber T) :
    ((sliceMapFib α T).obj a).1 = (Pseudofunctor.CoGrothendieck.map α).obj a.1 := rfl

/-- The fibre functor `sliceMapFib α T` is the total functor `CoGrothendieck.map α` on objects. -/
lemma sliceMapFib_obj_val (α : G ⟶ H) (T : C) (a : (totalProj G).Fiber T) :
    ((sliceMapFib α T).obj a).1 = (Pseudofunctor.CoGrothendieck.map α).obj a.1 :=
  sliceMapFib_obj_valAux α T a

private lemma sliceMapFib_map_valAux (α : G ⟶ H) (T : C) {a b : (totalProj G).Fiber T} (φ : a ⟶ b) :
    HEq ((sliceMapFib α T).map φ).1 ((Pseudofunctor.CoGrothendieck.map α).map φ.1) :=
  heq_of_eq (by
    change (Pseudofunctor.CoGrothendieck.map α).map φ.1 = _
    rfl)

/-- The fibre functor `sliceMapFib α T` is the total functor `CoGrothendieck.map α` on morphisms:
their underlying morphisms of total categories are equal up to the object identifications
`sliceMapFib_obj_val`. -/
lemma sliceMapFib_map_val (α : G ⟶ H) (T : C) {a b : (totalProj G).Fiber T} (φ : a ⟶ b) :
    HEq ((sliceMapFib α T).map φ).1 ((Pseudofunctor.CoGrothendieck.map α).map φ.1) :=
  sliceMapFib_map_valAux α T φ

end SliceMapValues

section CompValues

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

private theorem ofSliceMapComp_hom_app_valAux {S : Scheme.{u}}
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (hKS : K.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (β : H ⟶ K) (δ : F ⟶ K)
    (eSlice : Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β ≅
      Pseudofunctor.CoGrothendieck.map δ)
    (heSlice : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget K).map (eSlice.hom.app x) = 𝟙 x.base)
    (T : Scheme.{u}) (a : (totalProj F).Fiber T) :
    ((((StackOver.ofSliceMapComp hFG hHG hKG hFS hHS hKS α β δ eSlice heSlice).hom.as.app
        ⟨op T⟩).toNatTrans.app a).1) = eSlice.hom.app a.1 := rfl

/-- The value of the composite comparison `ofSliceMapComp` on a fibre object is `eSlice` on the
underlying total-category morphism (stated as a heterogeneous equality, since the endpoints are
expressed through the canonical slice maps). -/
theorem StackOver.ofSliceMapComp_hom_app_val {S : Scheme.{u}}
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (hKS : K.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (β : H ⟶ K) (δ : F ⟶ K)
    (eSlice : Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β ≅
      Pseudofunctor.CoGrothendieck.map δ)
    (heSlice : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget K).map (eSlice.hom.app x) = 𝟙 x.base)
    (T : Scheme.{u}) (a : (totalProj F).Fiber T) :
    HEq ((((StackOver.ofSliceMapComp hFG hHG hKG hFS hHS hKS α β δ eSlice heSlice).hom.as.app
        ⟨op T⟩).toNatTrans.app a).1) (eSlice.hom.app a.1) :=
  heq_of_eq (ofSliceMapComp_hom_app_valAux hFG hHG hKG hFS hHS hKS α β δ eSlice heSlice T a)

end CompValues

end HodgeAtoms.Stack
