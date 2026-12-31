module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_fixed_object

/-!
# The labels of a map to a stack with trivial action, restricted along a homomorphism of groups
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z r

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

local notation "Drop(" P ")" => (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor
local notation "Pt(" P ", " U ")" =>
  (LocallyDiscrete.mk ((P).singleObjSection.toFunctor.obj U))

/-- The values of a transformation do not change when its source and target are changed by equalities. -/
private theorem app_heq {B : Type*} [Bicategory B] {M M' N N' : B ⥤ᵖ Cat.{w, z}} (hM : M = M')
    (hN : N = N') {r : M ⟶ N} {r' : M' ⟶ N'} (h : HEq r r') (x : B) : HEq (r.app x) (r'.app x) := by
  subst hM hN
  obtain rfl := eq_of_heq h
  rfl

private theorem naturality_heq {B : Type*} [Bicategory B] {M M' N N' : B ⥤ᵖ Cat.{w, z}} (hM : M = M')
    (hN : N = N') {r : M ⟶ N} {r' : M' ⟶ N'} (h : HEq r r') {x y : B} (f : x ⟶ y) :
    HEq (r.naturality f) (r'.naturality f) := by
  subst hM hN
  obtain rfl := eq_of_heq h
  rfl

/-- The isomorphism of a label is determined by the functor and its naturality isomorphism. -/
private theorem label_heq {D E : Cat.{w, z}} {k k' : D ⟶ E} (hk : k = k') {s : D ⟶ D} {c : E ⟶ E}
    {n : s ≫ k ≅ k ≫ c} {n' : s ≫ k' ≅ k' ≫ c} (hn : HEq n n') (i : 𝟙 D ⟶ s) (j : c ⟶ 𝟙 E) (x : D)
    {l : k.toFunctor.obj x ≅ k.toFunctor.obj x} {l' : k'.toFunctor.obj x ≅ k'.toFunctor.obj x}
    (hl : l.hom = k.toFunctor.map (i.toNatTrans.app x) ≫ n.hom.toNatTrans.app x ≫
      j.toNatTrans.app (k.toFunctor.obj x))
    (hl' : l'.hom = k'.toFunctor.map (i.toNatTrans.app x) ≫ n'.hom.toNatTrans.app x ≫
      j.toNatTrans.app (k'.toFunctor.obj x)) : HEq l l' := by
  subst hk
  obtain rfl := eq_of_heq hn
  exact heq_of_eq (Iso.ext (hl.trans hl'.symm))

/-- Arrows given by pairs of a label and an arrow, after a change of labels. -/
private theorem bijective_aux {Λ Λ' : Type*} {ε : Λ → Λ'} (hε : Function.Bijective ε) {D E : Cat.{w, z}}
    {k k' : D ⟶ E} (hk : k = k') {c : E ⟶ E} (j : c ⟶ 𝟙 E) {m : Λ → (D ⟶ D)} {m' : Λ' → (D ⟶ D)}
    (hm : ∀ g, m g = m' (ε g)) (n : ∀ g, m g ≫ k ≅ k ≫ c) (n' : ∀ g, m' g ≫ k' ≅ k' ≫ c)
    (hn : ∀ g, HEq (n g) (n' (ε g))) (x y : D)
    (h : Function.Bijective (fun v : Σ g : Λ', x ⟶ (m' g).toFunctor.obj y =>
      (show k'.toFunctor.obj x ⟶ k'.toFunctor.obj y from k'.toFunctor.map v.2 ≫
        (n' v.1).hom.toNatTrans.app y ≫ j.toNatTrans.app (k'.toFunctor.obj y)))) :
    Function.Bijective (fun v : Σ g : Λ, x ⟶ (m g).toFunctor.obj y =>
      (show k.toFunctor.obj x ⟶ k.toFunctor.obj y from k.toFunctor.map v.2 ≫
        (n v.1).hom.toNatTrans.app y ≫ j.toNatTrans.app (k.toFunctor.obj y))) := by
  subst hk
  obtain rfl : m = fun g => m' (ε g) := funext hm
  obtain rfl : n = fun g => n' (ε g) := funext fun g => eq_of_heq (hn g)
  exact h.comp (Equiv.sigmaCongrLeft (β := fun g : Λ' => x ⟶ (m' g).toFunctor.obj y)
    (Equiv.ofBijective ε hε)).bijective

variable {C : Type u} [Category.{v} C] {H G : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
  {F K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} {A : CoherentGroupPresheafAction G F}
  {A' : CoherentGroupPresheafAction H F} (hA : A' = A.restrictGroup ρ)
  (q : A.action ⟶ (trivialCoherentAction G K).action) {r : A'.action ⟶ Drop(H).comp K}
  (hr : HEq r (CoherentGroupPresheafAction.restrictGroupHom ρ q))

include hA hr in
/-- The restriction of a map to a stack with trivial action has the same functors. -/
theorem restrictGroup_app_heq (U : Cᵒᵖ) : HEq (r.app Pt(H, U)) (q.app Pt(G, U)) := by
  subst hA
  exact app_heq rfl (congrArg (·.action) (trivialCoherentAction_restrictGroup ρ K)).symm
    (hr.trans (heq_of_eq (CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft ρ q))) Pt(H, U)

include hA hr in
/-- At an arrow with a label, the restriction of a map to a stack with trivial action is the map at the
arrow with the image label. -/
theorem restrictGroup_naturality_heq (U : Cᵒᵖ) (g : H.obj U) :
    HEq (r.naturality (singleObjSectionLabel (P := H) U g).toLoc)
      (q.naturality (singleObjSectionLabel (P := G) U (ρ.app U g)).toLoc) := by
  subst hA
  refine (naturality_heq rfl (congrArg (·.action) (trivialCoherentAction_restrictGroup ρ K)).symm
    (hr.trans (heq_of_eq (CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft ρ q)))
    (singleObjSectionLabel (P := H) U g).toLoc).trans ?_
  have h := HodgeAtoms.HomotopyFixedFiber.map_singleObjSectionLabel ρ U g
  exact congr_arg_heq (fun k : (G.singleObjSection.toFunctor.obj U ⟶ G.singleObjSection.toFunctor.obj U) =>
    q.naturality k.toLoc) h

/-- The automorphism given by a label is the one of the restricted map given by a label with this
image. -/
theorem trivialActionLabelIso_restrictGroup_heq
    (q : (trivialCoherentAction G F).action ⟶ (trivialCoherentAction G K).action)
    {r : (trivialCoherentAction H F).action ⟶ Drop(H).comp K}
    (hr : HEq r (CoherentGroupPresheafAction.restrictGroupHom ρ q)) (U : C) (g : H.obj (op U))
    (x : F.obj ⟨op U⟩) :
    HEq (trivialActionLabelIso H F K r U g x) (trivialActionLabelIso G F K q U (ρ.app (op U) g) x) := by
  have hA := (trivialCoherentAction_restrictGroup ρ F).symm
  exact label_heq (D := F.obj ⟨op U⟩) (E := K.obj ⟨op U⟩)
    (eq_of_heq (restrictGroup_app_heq ρ hA q hr (op U))) (restrictGroup_naturality_heq ρ hA q hr (op U) g)
    (F.mapId ⟨op U⟩).inv (K.mapId ⟨op U⟩).hom x (trivialActionLabelIso_hom H F K r U g x)
    (trivialActionLabelIso_hom G F K q U (ρ.app (op U) g) x)

include hA hr in
/-- If the arrows between the images of two points are given by exactly one pair of a label and an arrow,
this also holds for the labels of an isomorphic group. -/
theorem restrictGroup_labelledArrow_bijective (U : C) (hρ : Function.Bijective (ρ.app (op U)))
    (h : ∀ x y : A.action.obj Pt(G, op U), Function.Bijective (fun v : Σ g : G.obj (op U),
        x ⟶ (A.action.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
      (show (q.app Pt(G, op U)).toFunctor.obj x ⟶ (q.app Pt(G, op U)).toFunctor.obj y from
        (q.app Pt(G, op U)).toFunctor.map v.2 ≫
          (q.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
            (K.mapId ⟨op U⟩).hom.toNatTrans.app ((q.app Pt(G, op U)).toFunctor.obj y))))
    (x y : A'.action.obj Pt(H, op U)) :
    Function.Bijective (fun v : Σ g : H.obj (op U),
        x ⟶ (A'.action.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
      (show (r.app Pt(H, op U)).toFunctor.obj x ⟶ (r.app Pt(H, op U)).toFunctor.obj y from
        (r.app Pt(H, op U)).toFunctor.map v.2 ≫
          (r.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
            (K.mapId ⟨op U⟩).hom.toNatTrans.app ((r.app Pt(H, op U)).toFunctor.obj y))) := by
  have h₁ := restrictGroup_app_heq ρ hA q hr (op U)
  have h₂ := restrictGroup_naturality_heq ρ hA q hr (op U)
  subst hA
  exact bijective_aux (D := A.action.obj Pt(G, op U)) (E := K.obj ⟨op U⟩) hρ (eq_of_heq h₁)
    (K.mapId ⟨op U⟩).hom
    (m' := fun g => A.action.map (singleObjSectionLabel (P := G) (op U) g).toLoc)
    (fun g => congrArg (fun k : (G.singleObjSection.toFunctor.obj (op U) ⟶
      G.singleObjSection.toFunctor.obj (op U)) => A.action.map k.toLoc)
      (HodgeAtoms.HomotopyFixedFiber.map_singleObjSectionLabel ρ (op U) g))
    (fun g => r.naturality (singleObjSectionLabel (P := H) (op U) g).toLoc)
    (fun g => q.naturality (singleObjSectionLabel (P := G) (op U) g).toLoc) h₂ x y (h x y)

end HodgeAtoms.Stack
