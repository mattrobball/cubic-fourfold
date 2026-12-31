module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison between reindexing along a composite functor and
iterated reindexing: identity components, the identity functor's canonical
strong monoidal structure, and pseudonaturality given by the right unitor
followed by the inverse left unitor (the two transition functors are the
same functor). -/
def reindexCompComparison {B B' B'' : Type*} [Category* B] [Category* B'] [Category* B'']
    (k : B' ⥤ B) (l : B'' ⥤ B') {P : PicardStackDiagram B} {hP : P.Transition} :
    (P.reindex (l ⋙ k)).Hom ((P.reindex k).reindex l)
      (reindexTransition (l ⋙ k) hP) (reindexTransition l (reindexTransition k hP)) where
  toStrongTrans :=
    { app X := 𝟙 _
      naturality {X Y} f := Bicategory.rightUnitor (((P.reindex (l ⋙ k)).diagram.map f)) ≪≫
        (Bicategory.leftUnitor (((P.reindex k).reindex l).diagram.map f)).symm
      naturality_naturality {a b} {f g} θ := by
        obtain rfl := obj_ext_of_isDiscrete θ
        obtain rfl : θ = 𝟙 f := Subsingleton.elim _ _
        simp only [PrelaxFunctor.map₂_id]
        erw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
        simp only [Category.id_comp, Category.comp_id]
      naturality_id X := by
        ext A
        simp only [Cat.Hom₂.comp_app]
        erw [Cat.whiskerLeft_app, Cat.whiskerRight_app]
        erw [Pseudofunctor.comp_mapId]
        erw [Pseudofunctor.comp_mapId]
        simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app, PrelaxFunctor.map₂Iso_hom]
        erw [Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app]
        erw [Pseudofunctor.comp_mapId]
        simp [PrelaxFunctor.map₂_eqToHom]
        rfl
      naturality_comp f g := by
        obtain ⟨f⟩ := f
        obtain ⟨g⟩ := g
        ext A
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.rightUnitor_inv_app, Cat.leftUnitor_inv_app,
          Cat.rightUnitor_hom_app, Cat.associator_hom_app, Cat.associator_inv_app,
          Iso.trans_hom, Iso.symm_hom, Pseudofunctor.comp_mapComp,
          PrelaxFunctor.map₂Iso_hom]
        rw! (config := { transparency := .default }) (castMode := .all) [Functor.toPseudofunctor_map]
        rw! (config := { transparency := .default }) (castMode := .all) [Functor.toPseudofunctor_map]
        rw! (config := { transparency := .default }) (castMode := .all) [Functor.toPseudofunctor_map]
        rw! (config := { transparency := .default }) (castMode := .all) [Functor.toPseudofunctor_map]
        simp only [Quiver.Hom.toLoc, Functor.toPseudofunctor_mapComp, eqToIso.hom,
          PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app, eqToHom_refl]
        simp
        rw! (config := { transparency := .default }) (castMode := .all) [Category.id_comp,
          CategoryTheory.Functor.map_id, Category.comp_id]
        erw [Category.comp_id]
        rfl }
  braided X := by
    letI := (P.reindex (l ⋙ k)).monoidal X
    letI := (P.reindex (l ⋙ k)).symmetric X
    exact (inferInstance : (𝟭 ((P.reindex (l ⋙ k)).diagram.obj X)).Braided)
  naturalityMonoidal {X Y} f := by
    letI := (P.reindex (l ⋙ k)).monoidal X
    letI := (P.reindex (l ⋙ k)).monoidal Y
    letI := (P.reindex (l ⋙ k)).symmetric X
    letI := (P.reindex (l ⋙ k)).symmetric Y
    letI := reindexTransition (l ⋙ k) hP f
    change NatTrans.IsMonoidal
      (((P.reindex (l ⋙ k)).diagram.map f).toFunctor.rightUnitor.hom ≫
        ((P.reindex (l ⋙ k)).diagram.map f).toFunctor.leftUnitor.inv)
    exact (inferInstance : NatTrans.IsMonoidal
      (((P.reindex (l ⋙ k)).diagram.map f).toFunctor.rightUnitor.hom ≫
        ((P.reindex (l ⋙ k)).diagram.map f).toFunctor.leftUnitor.inv))

end HodgeAtoms.Stack.PicardStackDiagram
