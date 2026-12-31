module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell.label_id.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_comparison
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Labels of a cocone of the trivial action after postcomposition -/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z r

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ GrpCat.{r})
  {F Z W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition of a cocone with a map of pseudofunctors carries the label isomorphisms to
the label isomorphisms. -/
theorem trivialActionLabelIso_postcomp
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (d : Z ⟶ W) (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    (d.app ⟨op U⟩).toFunctor.map (trivialActionLabelIso P F Z q U g x).hom =
      (trivialActionLabelIso P F W
        (q ≫ (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.whiskerLeft d)
        U g x).hom := by
  let p₀ := (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor
  let a := (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩
  let f : a ⟶ a := (show a.as ⟶ a.as from ⟨𝟙 (op U), g⟩).toLoc
  let y : Z.obj ⟨op U⟩ := (q.app a).toFunctor.obj x
  have h₁ : ((d.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y) ≫
      ((W.mapId ⟨op U⟩).hom.toNatTrans.app ((d.app ⟨op U⟩).toFunctor.obj y)) =
      (d.app ⟨op U⟩).toFunctor.map ((Z.mapId ⟨op U⟩).hom.toNatTrans.app y) := by
    have h : ((d.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y) ≫
        ((W.mapId ⟨op U⟩).hom.toNatTrans.app ((d.app ⟨op U⟩).toFunctor.obj y)) =
        (d.app ⟨op U⟩).toFunctor.map ((Z.mapId ⟨op U⟩).hom.toNatTrans.app y) ≫
          𝟙 _ ≫ 𝟙 _ := congrArg (fun α => α.toNatTrans.app y) (d.naturality_id ⟨op U⟩)
    simpa only [Category.comp_id] using h
  have h₂ : ((q ≫ p₀.whiskerLeft d).naturality f).hom.toNatTrans.app x =
      (d.app ⟨op U⟩).toFunctor.map ((q.naturality f).hom.toNatTrans.app x) ≫
        (d.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y := by
    have h : ((q ≫ p₀.whiskerLeft d).naturality f).hom.toNatTrans.app x =
        𝟙 _ ≫ (d.app ⟨op U⟩).toFunctor.map ((q.naturality f).hom.toNatTrans.app x) ≫ 𝟙 _ ≫
          (d.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y ≫ 𝟙 _ := by
      rfl
    rw [h, Category.id_comp, Category.id_comp, Category.comp_id]
  rw [trivialActionLabelIso_hom, trivialActionLabelIso_hom, Functor.map_comp, Functor.map_comp]
  refine congrArg ((d.app ⟨op U⟩).toFunctor.map
    ((q.app a).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app x)) ≫ ·) ?_
  refine Eq.trans ?_ (congrArg (· ≫ (W.mapId ⟨op U⟩).hom.toNatTrans.app
    ((d.app ⟨op U⟩).toFunctor.obj y)) h₂).symm
  rw [Category.assoc, h₁]

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic cocones have conjugate label isomorphisms. -/
theorem trivialActionLabelIso_conj
    {p q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z} (e : p ≅ q)
    (U : C) (x : F.obj ⟨op U⟩) :
    let a := (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩
    ∃ i : (p.app a).toFunctor.obj x ≅ (q.app a).toFunctor.obj x, ∀ g : P.obj (op U),
      (trivialActionLabelIso P F Z p U g x).hom ≫ i.hom =
        i.hom ≫ (trivialActionLabelIso P F Z q U g x).hom := by
  intro a
  obtain ⟨i, hi⟩ := bigJFixed_label_natural e a x
  refine ⟨i, fun g => ?_⟩
  let f : a ⟶ a := (show a.as ⟶ a.as from ⟨𝟙 (op U), g⟩).toLoc
  have h : ((p.app a).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
        (p.naturality f).hom.toNatTrans.app x) ≫ (Z.map (𝟙 ⟨op U⟩)).toFunctor.map i.hom =
      i.hom ≫ (q.app a).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
        (q.naturality f).hom.toNatTrans.app x :=
    hi f ((F.mapId ⟨op U⟩).inv.toNatTrans.app x)
  have hn : (Z.map (𝟙 ⟨op U⟩)).toFunctor.map i.hom ≫
        (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((q.app a).toFunctor.obj x) =
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((p.app a).toFunctor.obj x) ≫ i.hom :=
    (Z.mapId ⟨op U⟩).hom.toNatTrans.naturality i.hom
  rw [trivialActionLabelIso_hom, trivialActionLabelIso_hom]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hn.symm))).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app
    ((q.app a).toFunctor.obj x)) h).trans ?_)
  · simp only [Category.assoc]
    rfl
  · simp only [Category.assoc]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- A map of pseudofunctors which descends a cocone isomorphic to the identity cocone sends every
label isomorphism to the identity. -/
theorem trivialActionLabelIso_map_eq_id_of_iso
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (d : Z ⟶ F)
    (e : q ≫ (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.whiskerLeft d ≅
      𝟙 ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp F))
    (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    (d.app ⟨op U⟩).toFunctor.map (trivialActionLabelIso P F Z q U g x).hom = 𝟙 _ := by
  let p₀ := (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor
  let I : F ⟶ F := 𝟙 F
  let q' : (trivialCoherentAction P F).action ⟶ p₀.comp F := q ≫ p₀.whiskerLeft d
  let e' : q' ≫ p₀.whiskerLeft I ≅ p₀.whiskerLeft I :=
    Bicategory.whiskerRightIso e (p₀.whiskerLeft I) ≪≫ λ_ _
  obtain ⟨i, hi⟩ := trivialActionLabelIso_conj P e' U x
  have h₁ := hi g
  have h₂ : (trivialActionLabelIso P F F (p₀.whiskerLeft I) U g x).hom = 𝟙 _ :=
    trivialActionLabelIso_whiskerLeft_hom_eq_id P F F I U g x
  rw [h₂, Category.comp_id] at h₁
  have h₃ : (trivialActionLabelIso P F F (q' ≫ p₀.whiskerLeft I) U g x).hom = 𝟙 _ := by
    rw [← cancel_mono i.hom, h₁]
    exact (Category.id_comp _).symm
  have h₄ : (trivialActionLabelIso P F F q' U g x).hom =
      (trivialActionLabelIso P F F (q' ≫ p₀.whiskerLeft I) U g x).hom :=
    trivialActionLabelIso_postcomp P q' I U g x
  exact (trivialActionLabelIso_postcomp P q d U g x).trans (h₄.trans h₃)

end HodgeAtoms.Stack
