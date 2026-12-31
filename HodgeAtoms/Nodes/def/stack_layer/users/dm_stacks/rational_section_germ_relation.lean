module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_representative

/-!
# The germ relation on representatives of rational sections

New-layer restatement (stacks in groupoids on all schemes of a universe `u`, no base) of the old
`rationalSectionGermRelation` (stated there for stacks over `Spec ℂ`; nothing in it uses the
complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Two representatives `(A, s_A)` and `(A', s_A')` of rational sections of an `O_X`-module `F`
on a stack in groupoids `X` are related when there is a dense open subset `B ⊆ A ∩ A'` of `|X|`
such that the components of `s_A` and `s_A'` agree on every étale object of `X` lying over `B`. -/
@[blueprint "def.stack_layer.users.dm_stacks.rational_section_germ_relation"]
def rationalSectionGermRelation (X : StackInGroupoids.{u})
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (r r' : rationalSectionRepresentative X F) : Prop :=
  ∃ B : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s},
    ∃ hBA : B.1 ⊆ r.denseOpen.val ∩ r'.denseOpen.val,
      (letI : Category (denseOpenEtaleSubcategory X B) :=
        ObjectProperty.FullSubcategory.category _
       letI : Category (denseOpenEtaleSubcategory X r.denseOpen) :=
        ObjectProperty.FullSubcategory.category _
       letI : Category (denseOpenEtaleSubcategory X r'.denseOpen) :=
        ObjectProperty.FullSubcategory.category _
       ∀ V : (denseOpenEtaleSubcategory X B)ᵒᵖ,
        let jA : denseOpenEtaleSubcategory X B ⥤ denseOpenEtaleSubcategory X r.denseOpen :=
          { obj := fun W => ⟨W.1, fun T g t => (hBA (W.2 T g t)).1⟩
            map := fun f => ObjectProperty.homMk f.hom
            map_id := fun _ => rfl
            map_comp := fun _ _ => ObjectProperty.hom_ext _ rfl }
        let jA' : denseOpenEtaleSubcategory X B ⥤ denseOpenEtaleSubcategory X r'.denseOpen :=
          { obj := fun W => ⟨W.1, fun T g t => (hBA (W.2 T g t)).2⟩
            map := fun f => ObjectProperty.homMk f.hom
            map_id := fun _ => rfl
            map_comp := fun _ _ => ObjectProperty.hom_ext _ rfl }
        r.sectionData.val ((jA.op).obj V) = r'.sectionData.val ((jA'.op).obj V))

end HodgeAtoms.Stack
