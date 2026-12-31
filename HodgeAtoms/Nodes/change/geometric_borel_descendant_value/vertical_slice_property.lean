module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_slice_ff
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

public section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Slice extension of a replete full subcategory remains a full
subcategory cut out by the original condition on each family. -/
theorem sliceExtensionMap_prop {S : Scheme.{0}}
    {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (P : G.ObjectProperty) [P.IsClosedUnderMapObj]
    (hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hp : ∀ U, (P.prop U).IsClosedUnderIsomorphisms) (T : Scheme.{0}) :
    ((sliceExtensionMap P.ι).app ⟨op T⟩).toFunctor.Full ∧
    ((sliceExtensionMap P.ι).app ⟨op T⟩).toFunctor.Faithful ∧
    ∀ z : (totalProj G).Fiber T,
      ((sliceExtensionMap P.ι).app ⟨op T⟩).toFunctor.essImage z ↔
        P.prop ⟨op z.val.base⟩ z.val.fiber := by
  have ff := sliceExtensionMap_fullyFaithful P.ι hg (fun U =>
    ⟨inferInstanceAs (P.prop ⟨op U⟩).ι.Full, inferInstanceAs (P.prop ⟨op U⟩).ι.Faithful⟩) T
  refine ⟨ff.1, ff.2, fun z => ?_⟩
  rw [sliceExtensionMap_essImage]
  change (P.prop ⟨op z.val.base⟩).ι.essImage z.val.fiber ↔ _
  constructor
  · rintro ⟨y,⟨e⟩⟩
    exact (hp _).of_iso e y.property
  · exact fun h => ⟨⟨_,h⟩,⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack
