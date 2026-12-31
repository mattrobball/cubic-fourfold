module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedSliceUnique
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison.api
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
public noncomputable section
open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

/-- A strong transformation between two equal pseudofunctors which is the identity on
objects and on restriction maps is isomorphic to the identity transformation. -/
theorem strongTrans_iso_id_of_eq {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{1, 2}}
    (h : F = G) (s : F ⟶ G)
    (hs : ∀ a, HEq (s.app a) (𝟙 (F.obj a)))
    (hn : ∀ {a b : B} (f : a ⟶ b) (x : F.obj a),
      HEq ((s.naturality f).hom.toNatTrans.app x) (𝟙 ((F.map f).toFunctor.obj x))) :
    Nonempty (s ≅ eqToHom h) := by
  subst h
  simp only [eqToHom_refl]
  have hs' : ∀ a, s.app a = (Pseudofunctor.StrongTrans.id F).app a := fun a => eq_of_heq (hs a)
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun a => eqToIso (hs' a)) ?_⟩
  intro a b f
  ext x
  have hs'' : ∀ a, s.app a = 𝟙 (F.obj a) := fun a => eq_of_heq (hs a)
  have e1 : ((F.map f ≫ s.app b).toFunctor.obj x) = (F.map f).toFunctor.obj x := by
    simp [hs'' b]
  have e2 : ((s.app a ≫ F.map f).toFunctor.obj x) = (F.map f).toFunctor.obj x := by
    simp [hs'' a]
  have hnat' : (s.naturality f).hom.toNatTrans.app x =
      eqToHom e1 ≫ 𝟙 ((F.map f).toFunctor.obj x) ≫ eqToHom e2.symm :=
    (conj_eqToHom_iff_heq _ _ e1 e2).2 (hn f x)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
  rw [hnat']
  simp [eqToIso.hom, eqToHom_map]
  exact CategoryTheory.Category.comp_id _

/-- Two transformations identified with opposite transports cancel up to isomorphism. -/
theorem changeReindexCancel {B : Type*} [Bicategory B] {F G : B}
    (h : F = G) (s : F ⟶ G) (t : G ⟶ F)
    (hs : Nonempty (s ≅ eqToHom h)) (ht : Nonempty (t ≅ eqToHom h.symm)) :
    Nonempty (s ≫ t ≅ 𝟙 _) := by
  subst h
  exact ⟨whiskerRightIso hs.some t ≪≫ (λ_ t) ≪≫ ht.some⟩

set_option backward.isDefEq.respectTransparency false in
/-- A change of slice acting identically on fibres and restriction arrows
cancels the comparison of simultaneous and iterated reindexing. -/
theorem reindexCompComparison_change {C : Type 1} [SmallCategory C] {U V : C}
    (j : V ⟶ U) (P : PicardStackDiagram.{1,1,2,1} Cᵒᵖ) (hP : P.Transition)
    (change : (Over.map j).op.toPseudofunctor.comp
        ((Over.forget U).op.toPseudofunctor.comp P.diagram) ⟶
        (Over.forget V).op.toPseudofunctor.comp P.diagram)
    (hc : ∀ Z : Over V, (change.app ⟨op Z⟩).toFunctor = 𝟭 _)
    (hn : ∀ {Z W : Over V} (r : Z ⟶ W) (x : P.diagram.obj ⟨op W.left⟩),
        HEq ((change.naturality r.op.toLoc).hom.toNatTrans.app x)
          (𝟙 ((P.diagram.map r.left.op.toLoc).toFunctor.obj x))) :
    Nonempty (change ≫ (PicardStackDiagram.reindexCompComparison
      (Over.forget U).op (Over.map j).op (P := P) (hP := hP)).toStrongTrans ≅ 𝟙 _) := by
  refine changeReindexCancel
    (toPseudofunctor_comp_comp_eq (Over.map j).op (Over.forget U).op P.diagram)
    _ _ (strongTrans_iso_id_of_eq _ change ?_ ?_) (strongTrans_iso_id_of_eq _ _ ?_ ?_)
  · intro a
    exact heq_of_eq (Cat.Hom.ext (hc a.as.unop))
  · intro a b f x
    exact hn f.as.unop x
  · intro a
    exact heq_of_eq (PicardStackDiagram.reindexCompComparison_app _ _ a)
  · intro a b f x
    rw [PicardStackDiagram.reindexCompComparison_naturality]
    simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app, Cat.rightUnitor_hom_app,
      Cat.leftUnitor_inv_app, eqToIso.hom, Cat.eqToHom_app, eqToHom_trans]
    refine (conj_eqToHom_iff_heq _ _ ?_ ?_).mp ?_
    · rw [PicardStackDiagram.reindexCompComparison_app]
      rfl
    · rw [PicardStackDiagram.reindexCompComparison_app]
      rfl

    · simp only [Category.id_comp, eqToHom_trans]

end HodgeAtoms.Stack.CotangentLocal
