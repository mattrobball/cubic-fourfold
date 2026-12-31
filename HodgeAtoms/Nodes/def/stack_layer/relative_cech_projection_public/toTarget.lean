module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_fibre_public.RelativeCechFibre

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits

universe u₁ u₂ u₃ v₁ v₂ v₃ w

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]

namespace RelativeCechFibre

/-- Apply `f` to the common source object of the lifts. -/
@[blueprint "relative_cech_projection"]
def toTarget (f : A ⥤ C) (t : B ⥤ C) (I : Type w) :
    RelativeCechFibre f t I ⥤ RelativeCechFibre (𝟭 C) t I where
  obj x := ⟨f.obj x.fst, x.snd, x.iso⟩
  map k := ⟨f.map k.fst, k.snd, k.w⟩
  map_id x := by
    apply CategoricalPullback.hom_ext
    · exact f.map_id _
    · rfl
  map_comp a b := by
    apply CategoricalPullback.hom_ext
    · exact f.map_comp _ _
    · rfl


end RelativeCechFibre
end HodgeAtoms.Stack
