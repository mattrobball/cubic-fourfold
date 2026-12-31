module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section
open CategoryTheory Opposite HodgeAtoms.Stack
open scoped Bicategory
namespace HodgeAtoms
universe u v r w z
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A labelled diagram recovering the unit-labelled evaluation gives
an ordinary diagram on the specified objects. Its comparison with the
canonical recovery lies over the identity on the original tests. -/
theorem unitLabelledRestriction {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    (P : LocallyDiscrete (Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{w,z})
    [∀ b, IsGroupoid (P.obj b)] {D : Type*} [Category* D] (R : D ⥤ C)
    (E : Dᵒᵖ ⥤ P.Grothendieck)
    (hE : E ⋙ Pseudofunctor.Grothendieck.forget P = R.op ⋙ G.singleObjSection.toFunctor) :
    let J := G.singleObjSection.toFunctor
    let F := J.toPseudofunctor.comp P
    let A : CoherentGroupPresheafAction G F := ⟨P, rfl⟩
    let I := labelledTotalInclusion P J
    let L := grothSectionFunctor P (unopUnop _)
    ∀ (hF : ∀ b : Cᵒᵖ, IsGroupoid (F.obj ⟨b⟩))
      (m : ∀ x, F.obj ⟨op (R.obj x)⟩),
      let X (x : D) : F.CoGrothendieck := ⟨R.obj x, m x⟩
      ∀ (c : ∀ {x y : D}, (x ⟶ y) → (I.obj (X x) ⟶ I.obj (X y)))
        (_hi : ∀ x, c (𝟙 x) = 𝟙 _)
        (_hc : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g)
        (e : ∀ x, L.obj (op (I.obj (X x))) = E.obj (op x))
        (_he : ∀ {x y} (f : x ⟶ y), L.map (c f).op ≫ eqToHom (e x) =
          eqToHom (e y) ≫ E.map f.op),
      ∃ (V : D ⥤ F.CoGrothendieck) (a : ∀ x, V.obj x = X x)
        (i : (coherentActionUnitLabelledDiagram A hF R E hE).val ≅ V),
        (∀ {x y} (f : x ⟶ y),
          I.map (eqToHom (a x).symm ≫ V.map f ≫ eqToHom (a y)) = c f) ∧
        ∀ x, (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 (R.obj x)) (i.hom.app x) := by
  intro J F A I L hF m X c hi hc e he
  let p := Pseudofunctor.Grothendieck.forget P
  have hb {x y} (f : x ⟶ y) : (c f).base.unop = J.map (R.map f).op := by
    have w := congrArg (fun k => p.map k) (he f)
    rw [p.map_comp, p.map_comp, eqToHom_map, eqToHom_map] at w
    have t := Functor.congr_hom hE f.op
    change p.map (E.map f.op) = _ at t
    rw [t, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans] at w
    change p.map (L.map (c f).op) = _
    erw [eqToHom_refl, Category.id_comp] at w
    exact (cancel_mono (eqToHom (Functor.congr_obj hE (op x)).symm)).mp w
  have lift (x y : D) (f : x ⟶ y) : ∃ k : X x ⟶ X y, k.base = R.map f ∧ I.map k = c f := by
    apply exists_labelledTotalInclusion_map_eq
    exact (congrArg Quiver.Hom.op (hb f)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  choose k kb ki using lift
  let V : D ⥤ F.CoGrothendieck :=
    { obj := X
      map := fun f => k _ _ f
      map_id := by
        intro x
        apply I.map_injective
        rw [ki, hi, I.map_id]
      map_comp := by
        intro x y z f g
        apply I.map_injective
        rw [ki, hc, I.map_comp, ki, ki] }
  have hV : V ⋙ Pseudofunctor.CoGrothendieck.forget F = R := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y f
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact kb x y f
  have recov : coherentActionRecoveryFunctor A hF V = E := by
    refine CategoryTheory.Functor.ext (fun x => e x.unop) ?_
    intro x y f
    change L.map (I.map (k _ _ f.unop)).op = _
    rw [ki, ← Category.assoc]
    erw [← he f.unop]
    simp
  subst E
  obtain ⟨i, hi'⟩ := coherentActionRecovery_iso A hF V R hV
  refine ⟨V, fun _ => rfl, i, ?_, hi'⟩
  intro x y f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ki _ _ f

end HodgeAtoms
