module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor

public section

open CategoryTheory Opposite
open scoped Bicategory

universe r w z v u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- A diagram over the unit labels with prescribed values in the original
fibres comes from a covariant total diagram over the same tests. -/
theorem actionSectionFunctor_lift {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} {D : Type*} [Category D]
    (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (R : D ⥤ C) (X : ∀ a, F.obj ⟨op (R.obj a)⟩)
    (T : Dᵒᵖ ⥤ A.action.Grothendieck)
    (i : ∀ a, T.obj (op a) ≅ (actionSectionFunctor A hF).obj (op ⟨R.obj a, X a⟩))
    (hi : ∀ a, ∃ e, (i a).hom.base = eqToHom e)
    (ht : ∀ {a b} (f : a ⟶ b), (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (G.singleObjSection.toFunctor.map (R.map f).op) (T.map f.op)) :
    ∃ (L : D ⥤ F.CoGrothendieck) (h : ∀ a, L.obj a = ⟨R.obj a, X a⟩),
      ∀ {a b} (f : a ⟶ b),
        let g := eqToHom (h a).symm ≫ L.map f ≫ eqToHom (h b)
        g.base = R.map f ∧
          (actionSectionFunctor A hF).map g.op = (i b).inv ≫ T.map f.op ≫ (i a).hom := by
  let Y (a) : F.CoGrothendieck := ⟨R.obj a, X a⟩
  let J := actionSectionFunctor A hF
  let P := Pseudofunctor.Grothendieck.forget A.action
  have lift {a b : D} (f : a ⟶ b) :
      ∃! g : Y a ⟶ Y b, g.base = R.map f ∧
        J.map g.op = (i b).inv ≫ T.map f.op ≫ (i a).hom := by
    apply actionSectionFunctor_existsUnique_map
    obtain ⟨ea, ha⟩ := hi a
    obtain ⟨eb, hb⟩ := hi b
    have hv : P.map (i b).inv = eqToHom eb.symm := by
      apply (cancel_epi (P.map (i b).hom)).mp
      rw [← P.map_comp, Iso.hom_inv_id, P.map_id, show P.map (i b).hom = _ from hb,
        eqToHom_trans, eqToHom_refl]
    have := ht f
    have hh := IsHomLift.fac' P (G.singleObjSection.toFunctor.map (R.map f).op) (T.map f.op)
    change P.map ((i b).inv ≫ T.map f.op ≫ (i a).hom) ≫ _ = _
    rw [P.map_comp, P.map_comp, hv, show P.map (i a).hom = _ from ha, hh]
    simp only [Category.assoc, eqToHom_trans]
    erw [eqToHom_refl, Category.comp_id, ← Category.assoc, eqToHom_trans]
  choose m hm hu using fun (a b : D) (f : a ⟶ b) => lift f
  let L : D ⥤ F.CoGrothendieck :=
    { obj := Y
      map := fun {a b} f => m a b f
      map_id := by
        intro a
        symm
        apply hu
        exact ⟨(R.map_id a).symm, by simp [J, Y]⟩
      map_comp := by
        intro a b c f g
        symm
        apply hu
        refine ⟨?_, ?_⟩
        · change (m a b f).base ≫ (m b c g).base = _
          rw [(hm _ _ f).1, (hm _ _ g).1, R.map_comp]
        · rw [op_comp, J.map_comp, (hm _ _ f).2, (hm _ _ g).2, op_comp, T.map_comp]
          simp }
  refine ⟨L, fun _ => rfl, ?_⟩
  intro a b f
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact hm a b f

end HodgeAtoms
