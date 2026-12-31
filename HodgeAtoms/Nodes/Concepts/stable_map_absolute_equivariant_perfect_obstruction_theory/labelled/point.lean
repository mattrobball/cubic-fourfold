module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.ordinary.api

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
universe u v r w z

theorem unitLabelledPointComparison {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} (A : CoherentGroupPresheafAction G F)
    [∀ b, IsGroupoid (A.action.obj b)] {D : Type*} [Category* D] (R : D ⥤ C)
    (E : Dᵒᵖ ⥤ A.action.Grothendieck)
    (hE : E ⋙ Pseudofunctor.Grothendieck.forget A.action = R.op ⋙ G.singleObjSection.toFunctor) :
    let J := G.singleObjSection.toFunctor
    let P := A.action
    let L := grothSectionFunctor P (unopUnop _)
    ∀ (hF : ∀ b : Cᵒᵖ, IsGroupoid (F.obj ⟨b⟩))
      (m : ∀ x, F.obj ⟨op (R.obj x)⟩)
      (m' : ∀ x, P.obj ⟨J.obj (op (R.obj x))⟩)
      (_hm : ∀ x, HEq (m x) (m' x)),
      let X (x : D) : F.CoGrothendieck := ⟨R.obj x, m x⟩
      let Z (x : D) : LabelledTotal P := ⟨op (J.obj (op (R.obj x))), m' x⟩
      ∀ (c : ∀ {x y : D}, (x ⟶ y) → (Z x ⟶ Z y))
        (_hi : ∀ x, c (𝟙 x) = 𝟙 _)
        (_hc : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g)
        (e : ∀ x, L.obj (op (Z x)) = E.obj (op x))
        (_he : ∀ {x y} (f : x ⟶ y), L.map (c f).op ≫ eqToHom (e x) =
          eqToHom (e y) ≫ E.map f.op),
        ∀ (Q : ∀ x y, (X x ⟶ X y) → (Z x ⟶ Z y) → Prop)
          (_q : ∀ x y (k : X x ⟶ X y) (g : Z x ⟶ Z y),
            k.base = g.base.unop.base.unop →
            HEq ((F.map k.base.op.toLoc).toFunctor.obj (m y))
              ((P.map g.base.unop.toLoc).toFunctor.obj (m' y)) →
            HEq k.fiber g.fiber → Q x y k g),
      let B := coherentActionUnitLabelledDiagram A hF R E hE
      ∃ i : ∀ x, B.val.obj x ≅ X x,
        (∀ x, (i x).hom.base = eqToHom (Functor.congr_obj B.property x)) ∧
        ∀ {x y} (f : x ⟶ y), Q x y ((i x).inv ≫ B.val.map f ≫ (i y).hom) (c f) := by
  intro J P L hF m m' hm X Z c hi hc e he Q q B
  obtain ⟨V, a, i, hV, hI⟩ := unitLabelledRestrictionWith G A R E hE hF m m' hm c hi hc e he Q q
  refine ⟨fun x => i.app x ≪≫ eqToIso (a x), ?_, ?_⟩
  · intro x
    let p := Pseudofunctor.CoGrothendieck.forget F
    have : p.IsHomLift (𝟙 (R.obj x)) (i.hom.app x) := hI x
    change p.map (i.hom.app x ≫ eqToHom (a x)) = _
    rw [p.map_comp, IsHomLift.fac' p (𝟙 (R.obj x)) _, eqToHom_map, Category.id_comp,
      eqToHom_trans, eqToHom_trans]
  · intro x y f
    change Q x y ((eqToHom (a x).symm ≫ i.inv.app x) ≫ B.val.map f ≫
      i.hom.app y ≫ eqToHom (a y)) (c f)
    have w : B.val.map f ≫ i.hom.app y = i.hom.app x ≫ V.map f := i.hom.naturality f
    rw [Category.assoc, ← Category.assoc (B.val.map f), w, Category.assoc, i.inv_hom_id_app_assoc]
    exact hV f

end HodgeAtoms
