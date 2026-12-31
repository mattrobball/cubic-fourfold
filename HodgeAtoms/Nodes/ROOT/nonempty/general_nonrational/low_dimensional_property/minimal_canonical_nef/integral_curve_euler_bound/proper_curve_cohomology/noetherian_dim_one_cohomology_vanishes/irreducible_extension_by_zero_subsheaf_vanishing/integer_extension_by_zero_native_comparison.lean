module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.CategoryTheory.Sites.ExtensionByZero.Basic

public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open TauCeti.CategoryTheory.PresheafExtensionByZero

universe u

namespace HodgeAtoms

/-- The full-or-zero subgroup presentation of open support agrees with extension by zero
of the restricted presheaf. -/
@[blueprint "integer_extension_by_zero_native_comparison"]
noncomputable def openSupportedSubgroupPresheafIso {T : TopCat.{u}}
    (W : Opens T) (G : T.Presheaf AddCommGrpCat.{u}) :
    let sub : ∀ U : Opens T, AddSubgroup (G.obj (op U)) := fun U =>
      @ite _ (U ≤ W) (Classical.propDecidable _) ⊤ ⊥
    let P : T.Presheaf AddCommGrpCat.{u} :=
      { obj := fun U => AddCommGrpCat.of (sub U.unop)
        map := fun {U U'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((G.map f).hom.comp (sub U.unop).subtype) (sub U'.unop)
            (fun x => by
              by_cases hUW : U.unop ≤ W
              · have hU'W : U'.unop ≤ W := f.unop.le.trans hUW
                simp [sub, hU'W]
              · have hx0 : (x : G.obj U) = 0 := by
                  simpa [sub, hUW] using x.2
                simp [hx0]))
        map_id := fun U => by ext x; simp
        map_comp := fun f g => by ext x; simp }
    P ≅ (functor W).obj ((Over.forget W).op ⋙ G) := by
  intro sub P
  classical
  let F := (Over.forget W).op ⋙ G
  let E := (functor W).obj F
  let ι : P ⟶ G :=
    { app := fun V => AddCommGrpCat.ofHom (sub V.unop).subtype
      naturality := fun V V' f => by ext x; rfl }
  have hzero (V : (Opens T)ᵒᵖ) (hV : ¬ V.unop ≤ W) : IsZero (P.obj V) := by
    have : Subsingleton (sub V.unop) := by
      rw [show sub V.unop = ⊥ by simp [sub, hV]]
      infer_instance
    exact AddCommGrpCat.isZero_of_subsingleton _
  let component (V : (Opens T)ᵒᵖ) : P.obj V ⟶ E.obj V :=
    if hV : V.unop ≤ W then ι.app V ≫ (evaluationIso W hV).inv.app F else 0
  have hnaturality (V V' : (Opens T)ᵒᵖ) (f : V ⟶ V') :
      P.map f ≫ component V' = component V ≫ E.map f := by
    by_cases hV : V.unop ≤ W
    · have hV' : V'.unop ≤ W := f.unop.le.trans hV
      have hf : f = (homOfLE f.unop.le).op := Subsingleton.elim _ _
      have heval : E.map f ≫ (evaluationIso W hV').hom.app F =
          (evaluationIso W hV).hom.app F ≫ G.map f := by
        rw [hf]
        exact map_comp_evaluationIso_hom_app W F _ hV
      apply (cancel_mono ((evaluationIso W hV').hom.app F)).mp
      simp only [component, dite_eq_left hV, dite_eq_left hV', Category.assoc, Iso.inv_hom_id_app,
        heval, Iso.inv_hom_id_app_assoc]
      exact (ι.naturality f).symm
    · exact (hzero V hV).eq_of_src _ _
  let α : P ⟶ E := ⟨component, hnaturality⟩
  have hα (V : (Opens T)ᵒᵖ) : IsIso (α.app V) := by
    by_cases hV : V.unop ≤ W
    · have : IsIso (ι.app V) := by
        rw [ConcreteCategory.isIso_iff_bijective]
        exact ⟨fun _ _ h => Subtype.ext h,
          fun x => ⟨⟨x, by simp [sub, hV]⟩, rfl⟩⟩
      change IsIso (component V)
      simp only [component, dite_eq_left hV]
      infer_instance
    · have hz : IsZero (E.obj V) := isZero_obj_of_not_le W F hV
      exact (hzero V hV).isIso hz _
  letI : IsIso α := NatIso.isIso_of_isIso_app α
  exact asIso α

end HodgeAtoms
