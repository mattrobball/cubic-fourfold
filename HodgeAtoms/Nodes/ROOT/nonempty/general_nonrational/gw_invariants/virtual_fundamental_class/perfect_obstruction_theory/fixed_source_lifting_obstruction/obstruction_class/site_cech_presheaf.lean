module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.WithTerminal.Basic

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms

universe v u vD uD

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type uD} [Category.{vD} D] [HasWeakSheafify J D] [HasGlobalSectionsFunctor J D]

/-- Extend sheaves as presheaves to the category with a freely adjoined terminal object,
where the value at the new object is the global sections object. -/
@[blueprint "HodgeAtoms.siteCechPresheaf"]
def siteCechPresheaf : Sheaf J D ⥤ (WithTerminal C)ᵒᵖ ⥤ D where
  obj F := (WithTerminal.opEquiv C).functor ⋙
    WithInitial.lift (Z := (Sheaf.Γ J D).obj F) F.obj
      (fun U => F.ΓRes U) (fun _ _ f => F.ΓRes_map f)
  map {F G} f := Functor.whiskerLeft (WithTerminal.opEquiv C).functor
    { app := fun U => match U with
        | WithInitial.of U => f.hom.app U
        | WithInitial.star => (Sheaf.Γ J D).map f
      naturality := by
        intro U V k
        cases U <;> cases V
        · exact f.hom.naturality k
        · exact PEmpty.elim k
        · exact (Sheaf.ΓRes_naturality f _).symm
        · simp }
  map_id F := by
    apply NatTrans.ext
    funext U
    obtain ⟨U⟩ := U
    cases U <;> simp [WithTerminal.opEquiv]
  map_comp f g := by
    apply NatTrans.ext
    funext U
    obtain ⟨U⟩ := U
    cases U <;> simp [WithTerminal.opEquiv]

end HodgeAtoms
