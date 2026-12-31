module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

@[expose] public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

universe w₃ w₂ w₁ v u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If the objects with property `P` also have property `Q` and, as objects of the full
sub-pseudofunctor on `Q`, property `R`, then the full sub-pseudofunctor on `P` includes fully
faithfully in the one on `R`, compatibly with the inclusions in `F`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.nested_full_inclusion"]
theorem exists_nestedFullInclusion {B : Type w₁} [Bicategory.{w₃, w₂, w₁} B]
    {F : B ⥤ᵖ Cat.{v, u}} (P Q : F.ObjectProperty) [P.IsClosedUnderMapObj]
    [Q.IsClosedUnderMapObj] (R : Q.fullsubcategory.ObjectProperty) [R.IsClosedUnderMapObj]
    (hQ : ∀ (T : B) (x : P.fullsubcategory.obj T), Q.prop T x.obj)
    (hR : ∀ (T : B) (x : P.fullsubcategory.obj T), R.prop T ⟨x.obj, hQ T x⟩) :
    ∃ inc : P.fullsubcategory.StrongTrans R.fullsubcategory,
      Nonempty ((show P.fullsubcategory ⟶ F from inc.vcomp (R.ι.vcomp Q.ι)) ≅ P.ι) ∧
      ∀ T : B, Nonempty ((inc.app T).toFunctor.FullyFaithful) := by
  let incApp (T : B) : P.fullsubcategory.obj T ⥤ R.fullsubcategory.obj T :=
    ObjectProperty.lift _ (ObjectProperty.lift _ (P.prop (X := T)).ι (fun x => hQ T x))
      (fun x => hR T x)
  let inc : P.fullsubcategory.StrongTrans R.fullsubcategory :=
    { app := fun T => Cat.Hom.ofFunctor (incApp T)
      naturality := fun f => Iso.refl _
      naturality_naturality := by
        intro a b f g η
        ext x
        apply ObjectProperty.hom_ext
        apply ObjectProperty.hom_ext
        simp [incApp]
      naturality_id := by
        intro a
        ext x
        apply ObjectProperty.hom_ext
        apply ObjectProperty.hom_ext
        simp [incApp]
      naturality_comp := by
        intro a b c f g
        ext x
        apply ObjectProperty.hom_ext
        apply ObjectProperty.hom_ext
        simp [incApp] }
  refine ⟨inc, ⟨Pseudofunctor.StrongTrans.isoMk (fun T => Iso.refl _) ?_⟩, fun T => ⟨?_⟩⟩
  · intro a b f
    ext x
    simp [inc, incApp, Pseudofunctor.StrongTrans.vcomp]
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  · exact
      { preimage := fun {x y} f => ObjectProperty.homMk f.hom.hom
        map_preimage := fun _ => rfl
        preimage_map := fun _ => rfl }

end HodgeAtoms.HilbertGraph
