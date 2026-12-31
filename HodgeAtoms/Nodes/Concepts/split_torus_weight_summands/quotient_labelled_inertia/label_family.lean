module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.label_pullback
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api

public section

open CategoryTheory Opposite
open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z r

set_option backward.isDefEq.respectTransparency false

/-- Naturality of the label isomorphism in the point, at a fixed label. -/
private theorem trivialActionLabelIso_hom_map {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r})
    (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (U : C) (g : P.obj (op U)) {x y : F.obj ⟨op U⟩} (ξ : x ⟶ y) :
    (trivialActionLabelIso P F Z q U g x).hom ≫
        (q.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.map ξ =
      (q.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.map ξ ≫
        (trivialActionLabelIso P F Z q U g y).hom := by
  rw [trivialActionLabelIso_hom, trivialActionLabelIso_hom]
  dsimp only
  have hnat' := (q.naturality ((show
      ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as ⟶
      ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as from
      ⟨𝟙 (op U), g⟩).toLoc)).hom.toNatTrans.naturality_assoc ξ
    ((Z.mapId ⟨op U⟩).hom.toNatTrans.app
      ((q.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.obj y))
  have heY := (F.mapId ⟨op U⟩).inv.toNatTrans.naturality ξ
  have heZ := (Z.mapId ⟨op U⟩).hom.toNatTrans.naturality
    ((q.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.map ξ)
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hnat'
  simp only [Cat.Hom.id_toFunctor, Functor.id_map] at heY heZ
  have htriv : ((trivialCoherentAction P F).action.map
      ((show
        ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as ⟶
        ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as from
        ⟨𝟙 (op U), g⟩).toLoc)).toFunctor.map ξ =
      (F.map (𝟙 ⟨op U⟩)).toFunctor.map ξ := rfl
  have htgt : (((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z).map
      ((show
        ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as ⟶
        ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as from
        ⟨𝟙 (op U), g⟩).toLoc)).toFunctor.map
        ((q.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.map ξ) =
      (Z.map (𝟙 ⟨op U⟩)).toFunctor.map
        ((q.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.map ξ) := rfl
  simp only [htriv, htgt] at hnat'
  simp only [Category.assoc]
  rw [← heZ, ← hnat', ← Functor.map_comp_assoc, ← heY, Functor.map_comp]
  simp only [Category.assoc]

/-- For a strong transformation `q'` from a trivial action, transported along any equalities of
pseudofunctors to `j' : F ⟶ Z`, the label isomorphisms give endomorphisms of the values of `j'`
whose vertical arrows are natural for the total functor of `j'`, for labels compatible with the
base of the arrow. -/
@[blueprint "trivial_action_label_total_naturality"]
theorem exists_trivialActionLabel_family {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r})
    (F₀ Z₀ F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (q' : (trivialCoherentAction P F₀).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z₀)
    (h₂ : P.singleObjSection.toFunctor.toPseudofunctor.comp (trivialCoherentAction P F₀).action = F)
    (hW : P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z₀) = Z)
    (j' : F ⟶ Z)
    (hj : j' = h₂ ▸ hW ▸ P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q') :
    ∃ L : ∀ (U : C) (_ : P.obj (op U)) (x : F.obj ⟨op U⟩),
        (j'.app ⟨op U⟩).toFunctor.obj x ≅ (j'.app ⟨op U⟩).toFunctor.obj x,
      (∀ (a b : F.CoGrothendieck) (φ : a ⟶ b) (g : P.obj (op a.base)) (g' : P.obj (op b.base)),
        g = P.map φ.base.op g' →
        (Pseudofunctor.CoGrothendieck.map j').map φ ≫
            (Pseudofunctor.CoGrothendieck.ι Z b.base).map (L b.base g' b.fiber).hom =
          (Pseudofunctor.CoGrothendieck.ι Z a.base).map (L a.base g a.fiber).hom ≫
            (Pseudofunctor.CoGrothendieck.map j').map φ) ∧
      ∀ (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩) (x₀ : F₀.obj ⟨op U⟩), HEq x x₀ →
        HEq ((j'.app ⟨op U⟩).toFunctor.obj x)
            ((q'.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.obj x₀) ∧
          HEq (L U g x).hom (trivialActionLabelIso P F₀ Z₀ q' U g x₀).hom := by
  subst h₂ hW hj
  refine ⟨fun U g x => trivialActionLabelIso P F₀ Z₀ q' U g x, ?_, fun U g x x₀ h => ?_⟩
  · intro a b φ g g' hg
    subst hg
    refine (comp_ι_map_eq _ _).trans (Eq.trans ?_ (ι_map_comp_eq _ _).symm)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    have hpull := trivialActionLabelIso_hom_pull P F₀ Z₀ q' φ.base g' b.fiber
    have hmap := trivialActionLabelIso_hom_map P F₀ Z₀ q' a.base (P.map φ.base.op g') φ.fiber
    change ((q'.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op a.base⟩)).toFunctor.map
            φ.fiber ≫
          (q'.naturality ((P.singleObjSection.toFunctor.toPseudofunctor).map
            φ.base.op.toLoc)).hom.toNatTrans.app b.fiber) ≫
        (Z₀.map φ.base.op.toLoc).toFunctor.map
          (trivialActionLabelIso P F₀ Z₀ q' b.base g' b.fiber).hom =
      (trivialActionLabelIso P F₀ Z₀ q' a.base (P.map φ.base.op g') a.fiber).hom ≫
        (q'.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op a.base⟩)).toFunctor.map
            φ.fiber ≫
          (q'.naturality ((P.singleObjSection.toFunctor.toPseudofunctor).map
            φ.base.op.toLoc)).hom.toNatTrans.app b.fiber
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) hpull).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ _) hmap.symm
  · obtain rfl := eq_of_heq h
    exact ⟨HEq.rfl, HEq.rfl⟩

end HodgeAtoms.Stack
