module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe v u r

/-- The label of an arrow between two families over the identity section
restricts along any commuting square. For vertical arrows it determines
their full projection to the delooped group. -/
theorem exists_natural_label_of_action_family
    {C : Type u} [Category.{v} C] {D L : Type*} [Category* D] [Category* L]
    (G : Cᵒᵖ ⥤ GrpCat.{r}) (P : L ⥤ Grothendieck (deloopedPresheaf G))
    (J : D ⥤ Cᵒᵖ) (B E : D ⥤ L)
    (hB : B ⋙ P = J ⋙ G.singleObjSection.toFunctor)
    (hE : E ⋙ P = J ⋙ G.singleObjSection.toFunctor) :
    ∃ l : ∀ d, (B.obj d ⟶ E.obj d) → G.obj (J.obj d),
      (∀ d a t, P.map a = eqToHom (Functor.congr_obj hB d) ≫
        singleObjSectionLabel (P := G) (J.obj d) t ≫ eqToHom (Functor.congr_obj hE d).symm ↔
        (P ⋙ Grothendieck.forget (deloopedPresheaf G)).IsHomLift (𝟙 (J.obj d)) a ∧ l d a = t) ∧
      ∀ {d d' : D} (f : d ⟶ d') a b, a ≫ E.map f = B.map f ≫ b →
        G.map (J.map f) (l d a) = l d' b := by
  let K := J ⋙ G.singleObjSection.toFunctor
  let U := Grothendieck.forget (deloopedPresheaf G)
  let N (d : D) (a : B.obj d ⟶ E.obj d) : K.obj d ⟶ K.obj d :=
    eqToHom (Functor.congr_obj hB d).symm ≫ P.map a ≫ eqToHom (Functor.congr_obj hE d)
  refine ⟨fun d a => G.singleObjFiber (N d a), ?_, ?_⟩
  · intro d a t
    let T := singleObjSectionLabel (P := G) (J.obj d) t
    have hv : U.map (N d a) = 𝟙 (J.obj d) ↔ (P ⋙ U).IsHomLift (𝟙 (J.obj d)) a := by
      unfold N
      rw [U.map_comp, U.map_comp (P.map a), eqToHom_map, eqToHom_map]
      constructor
      · intro h
        exact IsHomLift.of_fac (P ⋙ U) _ a (congrArg U.obj (Functor.congr_obj hB d))
          (congrArg U.obj (Functor.congr_obj hE d)) h.symm
      · intro h
        exact (IsHomLift.fac (P ⋙ U) (𝟙 (J.obj d)) a).symm
    have he : P.map a = eqToHom (Functor.congr_obj hB d) ≫ T ≫
        eqToHom (Functor.congr_obj hE d).symm ↔ N d a = T := by
      constructor
      · intro h
        unfold N
        rw [h]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      · intro h
        rw [← h]
        unfold N
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
    refine he.trans ?_
    rw [← hv]
    constructor
    · intro h
      change U.map (N d a) = 𝟙 (J.obj d) ∧ G.singleObjFiber (N d a) = t
      rw [h]
      exact ⟨rfl, G.singleObjFiber_def T⟩
    · rintro ⟨hb, ht⟩
      refine Grothendieck.ext _ _ hb ?_
      exact (Category.id_comp _).trans ((G.singleObjFiber_def _).symm.trans ht)
  · intro d d' f a b h
    have hn : N d a ≫ K.map f = K.map f ≫ N d' b := by
      have hh : P.map a ≫ P.map (E.map f) = P.map (B.map f) ≫ P.map b := by
        rw [← P.map_comp, h, P.map_comp]
      have he : P.map (E.map f) = _ := Functor.congr_hom hE f
      have hb : P.map (B.map f) = _ := Functor.congr_hom hB f
      have hh' := congrArg (fun m : P.obj (B.obj d) ⟶ P.obj (E.obj d') =>
        eqToHom (Functor.congr_obj hB d).symm ≫ m ≫ eqToHom (Functor.congr_obj hE d')) hh
      rw [he, hb] at hh'
      unfold N
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] at hh' ⊢
      exact hh'
    have hs : G.singleObjFiber (K.map f) = 1 :=
      (G.singleObjFiber_def _).trans (G.singleObjSection_map (J.map f))
    have hh := congrArg (fun m : K.obj d ⟶ K.obj d' => G.singleObjFiber m) hn
    rw [G.singleObjFiber_comp (N d a) (K.map f), G.singleObjFiber_comp (K.map f) (N d' b), hs, map_one, mul_one, one_mul] at hh
    exact hh

end HodgeAtoms.Stack
