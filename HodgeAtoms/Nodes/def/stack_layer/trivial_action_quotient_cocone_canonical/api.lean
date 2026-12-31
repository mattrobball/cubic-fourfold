module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.trivial_action_descent.base

/-! # Unfolding API for `restrictGroupHom` at `𝟙 G` and `stackActionQuotientTotalMap` fibers -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))

set_option backward.isDefEq.respectTransparency false in
private theorem grothendieck_map_whiskerRight_id :
    Grothendieck.map (Functor.whiskerRight (𝟙 (yonedaGrp.obj G))
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) = 𝟭 _ := by
  have hwh : Functor.whiskerRight (𝟙 (yonedaGrp.obj G))
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat) = 𝟙 _ := by
    apply NatTrans.ext
    funext U
    simp
  rw [hwh]
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {a b} f => ?_)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Grothendieck.ext _ _ rfl ?_
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a morphism between trivial coherent actions along `yonedaGrp.map (𝟙 G)` is
heterogeneously equal to the original morphism. -/
theorem restrictGroupHom_trivial_id_heq
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (q : (trivialCoherentAction (yonedaGrp.obj G) F).action ⟶
      (trivialCoherentAction (yonedaGrp.obj G) H).action) :
    HEq (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 G))
        (A := trivialCoherentAction (yonedaGrp.obj G) F)
        (A' := trivialCoherentAction (yonedaGrp.obj G) H) q) q := by
  have hgen : ∀ (ρ : yonedaGrp.obj G ⟶ yonedaGrp.obj G) (hρ : ρ = 𝟙 _),
      HEq (CoherentGroupPresheafAction.restrictGroupHom ρ
          (A := trivialCoherentAction (yonedaGrp.obj G) F)
          (A' := trivialCoherentAction (yonedaGrp.obj G) H) q) q := by
    rintro ρ rfl
    have hmap : Grothendieck.map (Functor.whiskerRight (𝟙 (yonedaGrp.obj G))
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) = 𝟭 _ := grothendieck_map_whiskerRight_id G
    have h1 : ∀ (J : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤
          Grothendieck (deloopedPresheaf (yonedaGrp.obj G))), J = 𝟭 _ →
        HEq (J.toPseudofunctor.whiskerLeft q) q := by
      rintro J rfl
      have hsrc : (𝟭 _).toPseudofunctor.comp
          (trivialCoherentAction (yonedaGrp.obj G) F).action =
          (trivialCoherentAction (yonedaGrp.obj G) F).action := by
        have h := congrArg CoherentGroupPresheafAction.action
          (trivialCoherentAction_restrictGroup (𝟙 (yonedaGrp.obj G)) F)
        simpa only [CoherentGroupPresheafAction.restrictGroup, hmap] using h
      have htgt : (𝟭 _).toPseudofunctor.comp
          (trivialCoherentAction (yonedaGrp.obj G) H).action =
          (trivialCoherentAction (yonedaGrp.obj G) H).action := by
        have h := congrArg CoherentGroupPresheafAction.action
          (trivialCoherentAction_restrictGroup (𝟙 (yonedaGrp.obj G)) H)
        simpa only [CoherentGroupPresheafAction.restrictGroup, hmap] using h
      have transfer : ∀ {P P' Q Q' : LocallyDiscrete
            (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) ⥤ᵖ Cat.{u, u + 1}}
          {u : P ⟶ Q} {v : P' ⟶ Q'} (hP : P = P') (hQ : Q = Q')
          (happ : ∀ x, HEq (u.app x) (v.app x))
          (hnat : ∀ {a b} (φ : a ⟶ b), HEq (u.naturality φ) (v.naturality φ)),
          HEq u v := by
        intro P P' Q Q' u v hP hQ happ hnat
        subst hP hQ
        apply heq_of_eq
        cases u with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
        cases v with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
        have happ' : app₁ = app₂ := funext fun x => eq_of_heq (happ x)
        subst happ'
        congr 1
        funext a b φ
        exact eq_of_heq (hnat φ)
      exact transfer hsrc htgt (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    exact h1 _ hmap
  exact hgen (yonedaGrp.map (𝟙 G)) (yonedaGrp.map_id G)

private theorem mapNatTrans_fiber_eq {C : Type*} [Category* C]
    {F₁ F₂ : Cᵒᵖ ⥤ Cat.{u + 1, u + 1}} (nat : F₁ ⟶ F₂)
    {y₁ y₂ : (F₁.toPseudofunctor.comp (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').CoGrothendieck}
    (φ : y₁ ⟶ y₂) :
    ((Pseudofunctor.CoGrothendieck.map
        ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans nat)).map φ).fiber =
      (nat.app (op y₁.base)).toFunctor.map φ.fiber ≫
        eqToHom (by
          have h := congrArg (fun k => k.toFunctor.obj y₂.fiber) (nat.naturality φ.base.op)
          exact h) := by
  change (nat.app (op y₁.base)).toFunctor.map φ.fiber ≫
      (((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans nat).naturality
        φ.base.op.toLoc).hom.toNatTrans.app y₂.fiber = _
  rw [Pseudofunctor.mapNatTrans_naturality]
  exact congrArg ((nat.app (op y₁.base)).toFunctor.map φ.fiber ≫ ·)
    (id_toPseudofunctor'_isoMapOfCommSq_app_local _ y₂.fiber)

private theorem mapNatTrans_fiber_apply_heq {C : Type*} [Category* C]
    {F₁ F₂ : Cᵒᵖ ⥤ Cat.{u + 1, u + 1}} (nat : F₁ ⟶ F₂)
    {y₁ y₂ : (F₁.toPseudofunctor.comp (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').CoGrothendieck}
    (φ : y₁ ⟶ y₂) {D : Type*} [Category* D]
    (H : (F₂.obj (op y₁.base)) ⥤ D) :
    HEq (H.map ((Pseudofunctor.CoGrothendieck.map
        ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans nat)).map φ).fiber)
      (H.map ((nat.app (op y₁.base)).toFunctor.map φ.fiber)) := by
  have h1 : H.map ((Pseudofunctor.CoGrothendieck.map
      ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans nat)).map φ).fiber =
      H.map ((nat.app (op y₁.base)).toFunctor.map φ.fiber) ≫
        eqToHom (congrArg (fun k => H.obj (k.toFunctor.obj y₂.fiber))
          (nat.naturality φ.base.op)) :=
    (congrArg H.map (mapNatTrans_fiber_eq nat φ)).trans
      ((H.map_comp _ _).trans (congrArg _ (eqToHom_map H _)))
  exact (heq_of_eq h1).trans (comp_eqToHom_heq _ _)

/-- The fiber component of `(stackActionQuotientTotalMap G q).map φ` evaluated at a labelled
point `l` equals `(Pseudofunctor.Grothendieck.map q).map` of the fiber component of `φ` at `l`. -/
theorem stackActionQuotientTotalMap_fiber_app
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (q : A.action ⟶ B.action)
    {y₁ y₂ : StackActionQuotientTotal G A} (φ : y₁ ⟶ y₂)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y₁.base)) :
    HEq ((Functor.Fiber.fiberInclusion.map ((stackActionQuotientTotalMap G q).map φ).fiber).app l)
      ((Pseudofunctor.Grothendieck.map q).map
        ((Functor.Fiber.fiberInclusion.map φ.fiber).app l)) :=
  mapNatTrans_fiber_apply_heq
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G q))
    φ (Functor.Fiber.fiberInclusion ⋙ (evaluation _ _).obj l)

/-- Evaluating `(stackActionQuotientTotalMap G q).obj y` at `l` applies
`Pseudofunctor.Grothendieck.map q` to `y.fiber.val.obj l`. -/
theorem stackActionQuotientTotalMap_obj_val
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (q : A.action ⟶ B.action)
    (y : StackActionQuotientTotal G A)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    ((stackActionQuotientTotalMap G q).obj y).fiber.val.obj l =
      (Pseudofunctor.Grothendieck.map q).obj (y.fiber.val.obj l) := by
  rfl

/-- Applying `((stackActionQuotientTotalMap G q).obj y).fiber.val.map a` applies
`(Pseudofunctor.Grothendieck.map q).map` to `y.fiber.val.map a`. -/
theorem stackActionQuotientTotalMap_obj_map
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (q : A.action ⟶ B.action)
    (y : StackActionQuotientTotal G A)
    {l₁ l₂ : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : l₁ ⟶ l₂) :
    HEq (((stackActionQuotientTotalMap G q).obj y).fiber.val.map a)
      ((Pseudofunctor.Grothendieck.map q).map (y.fiber.val.map a)) := by
  exact HEq.rfl

end HodgeAtoms.Stack
