module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.coherent_action_restriction_public.restrictGroupHom
import all HodgeAtoms.Nodes.def.stack_layer.coherent_action_restriction_public.restrictGroupHom
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering a group-restricted equivariant morphism, transported to a common
target, by the source single-object section is heterogeneously the whiskering of
the original morphism by the target single-object section. -/
theorem CoherentGroupPresheafAction.restrictGroupHom_singleObjSection_heq_of_heq
    {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {A : CoherentGroupPresheafAction G F} {A' : CoherentGroupPresheafAction G F'}
    (f : A.action ⟶ A'.action)
    {Q : LocallyDiscrete (Grothendieck (H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{w, z}}
    {e : (A.restrictGroup ρ).action ⟶ Q}
    (hQ : Q = (A'.restrictGroup ρ).action)
    (he : HEq e (CoherentGroupPresheafAction.restrictGroupHom ρ f)) :
    HEq (H.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft e)
      (G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f) := by
  subst hQ
  have hEq : e = CoherentGroupPresheafAction.restrictGroupHom ρ f := eq_of_heq he
  subst hEq
  show HEq (H.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft f))
      (G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
  have hfun : H.singleObjSection.toFunctor ⋙ Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) =
        G.singleObjSection.toFunctor := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro a b fab
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    refine Grothendieck.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.id_comp]
    have hl := CategoryTheory.Functor.singleObjFiber_map_whiskerRight
      (F := H) (F' := G) (𝟭 Cᵒᵖ) (show (𝟭 Cᵒᵖ) ⋙ H ⟶ G from ρ)
      (H.singleObjSection.toFunctor.map fab)
    simp only [CategoryTheory.Functor.singleObjFiber_def] at hl
    refine hl.trans ?_
    convert map_one (ρ.app b).hom using 1
  have hcomp_pf : (H.singleObjSection.toFunctor ⋙ Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor =
      H.singleObjSection.toFunctor.toPseudofunctor.comp
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor := by
    unfold Functor.toPseudofunctor
    simp only [Pseudofunctor.comp, PrelaxFunctor.comp]
    congr 1
    · funext x
      exact Iso.ext (Subsingleton.elim _ _)
    · funext x y z φ ψ
      exact Iso.ext (Subsingleton.elim _ _)
  have hpf : H.singleObjSection.toFunctor.toPseudofunctor.comp
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor =
      G.singleObjSection.toFunctor.toPseudofunctor := by
    rw [← hcomp_pf]
    exact congrArg Functor.toPseudofunctor hfun
  have transfer : ∀ {P P' Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      {u : P ⟶ Q} {v : P' ⟶ Q'} (hP : P = P') (hQ : Q = Q')
      (happ : ∀ x, HEq (u.app x) (v.app x))
      (hnat : ∀ {a b} (φ : a ⟶ b), HEq (u.naturality φ) (v.naturality φ)),
      HEq u v := by
    intro P P' Q Q' u v hP hQ happ hnat
    subst hP
    subst hQ
    apply heq_of_eq
    cases u with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
    cases v with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
    have happ' : app₁ = app₂ := funext fun x => eq_of_heq (happ x)
    subst happ'
    congr 1
    funext a b φ
    exact eq_of_heq (hnat φ)
  have E1A : (H.singleObjSection.toFunctor ⋙ Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
        A.action =
      H.singleObjSection.toFunctor.toPseudofunctor.comp
        ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A.action) := by
    simp only [Pseudofunctor.comp, PrelaxFunctor.comp]
    congr 1
    · funext x
      exact Pseudofunctor.toPseudofunctor_comp_comp_mapId H.singleObjSection.toFunctor
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action x
    · funext x y z φ ψ
      exact Pseudofunctor.toPseudofunctor_comp_comp_mapComp H.singleObjSection.toFunctor
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action φ ψ
  have E1A' : (H.singleObjSection.toFunctor ⋙ Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
        A'.action =
      H.singleObjSection.toFunctor.toPseudofunctor.comp
        ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A'.action) := by
    simp only [Pseudofunctor.comp, PrelaxFunctor.comp]
    congr 1
    · funext x
      exact Pseudofunctor.toPseudofunctor_comp_comp_mapId H.singleObjSection.toFunctor
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A'.action x
    · funext x y z φ ψ
      exact Pseudofunctor.toPseudofunctor_comp_comp_mapComp H.singleObjSection.toFunctor
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A'.action φ ψ
  have EassocA : (H.singleObjSection.toFunctor.toPseudofunctor.comp
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor).comp A.action =
      H.singleObjSection.toFunctor.toPseudofunctor.comp
        ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A.action) := by
    rw [← hcomp_pf]
    exact E1A
  have EassocA' : (H.singleObjSection.toFunctor.toPseudofunctor.comp
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor).comp A'.action =
      H.singleObjSection.toFunctor.toPseudofunctor.comp
        ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A'.action) := by
    rw [← hcomp_pf]
    exact E1A'
  have stepAssoc : HEq (H.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft f))
      ((H.singleObjSection.toFunctor.toPseudofunctor.comp
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor).whiskerLeft f) :=
    transfer EassocA.symm EassocA'.symm (fun x => HEq.rfl) (fun φ => HEq.rfl)
  have step2 : HEq ((H.singleObjSection.toFunctor.toPseudofunctor.comp
        (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor).whiskerLeft f)
      (G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f) := by
    rw [hpf]
  exact stepAssoc.trans step2

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the identity morphism of a coherent action along the identity
homomorphism of group presheaves is the identity morphism of the restricted
action. -/
theorem CoherentGroupPresheafAction.restrictGroupHom_id_of_id
    {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} {A : CoherentGroupPresheafAction G F}
    {ρ : G ⟶ G} (hρ : ρ = 𝟙 G) :
    CoherentGroupPresheafAction.restrictGroupHom ρ (𝟙 A.action) =
      𝟙 ((A.restrictGroup ρ).action) := by
  subst hρ
  show (Grothendieck.map (Functor.whiskerRight (𝟙 G)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft
        (𝟙 A.action) = 𝟙 _
  rfl

end HodgeAtoms
