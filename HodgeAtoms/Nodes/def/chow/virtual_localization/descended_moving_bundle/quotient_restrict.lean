module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

/-!
# Restricting a square of equivariant maps along a homomorphism of groups
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

local notation "Drop(" G ")" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
local notation "One(" G ")" => (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor

/-- Precomposition of an isomorphism of composites, after changing all sources and targets by equalities. -/
private theorem exists_precomp_iso {B B' : Type*} [Bicategory B] [Bicategory B'] (R : B ⥤ᵖ B')
    {A₁ A₂ M₁ M₂ : B' ⥤ᵖ Cat.{u, u + 1}} {A₁' A₂' M₁' M₂' : B ⥤ᵖ Cat.{u, u + 1}}
    (hA₁ : A₁' = R.comp A₁) (hA₂ : A₂' = R.comp A₂) (hM₁ : M₁' = R.comp M₁) (hM₂ : M₂' = R.comp M₂)
    {α : A₁ ⟶ A₂} {q : A₁ ⟶ M₁} {q' : A₂ ⟶ M₂} {d : M₁ ⟶ M₂} (θ : q ≫ d ≅ α ≫ q')
    {α' : A₁' ⟶ A₂'} (hα : HEq α' (R.whiskerLeft α)) {d' : M₁' ⟶ M₂'} (hd : HEq d' (R.whiskerLeft d)) :
    ∃ (r : A₁' ⟶ M₁') (r' : A₂' ⟶ M₂'), HEq r (R.whiskerLeft q) ∧ HEq r' (R.whiskerLeft q') ∧
      Nonempty (r ≫ d' ≅ α' ≫ r') := by
  subst hA₁ hA₂ hM₁ hM₂
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hd
  let i : R.whiskerLeft (q ≫ d) ≅ R.whiskerLeft (α ≫ q') :=
    { hom := R.whiskerLeft₂ θ.hom
      inv := R.whiskerLeft₂ θ.inv
      hom_inv_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, Iso.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
      inv_hom_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, Iso.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }
  exact ⟨_, _, HEq.rfl, HEq.rfl, ⟨(R.whiskerLeftComp q d).symm ≪≫ i ≪≫ R.whiskerLeftComp α q'⟩⟩

variable {S : Scheme.{u}} {T G : Grp (Over S)} (ρ : T ⟶ G)

/-- Let `q` and `q'` be equivariant maps from `F` and `X` to stacks `K` and `K'` with trivial action, let `α`
be an equivariant map from `F` to `X` and `d` a map from `K` to `K'` with `q ≫ d ≅ α ≫ q'`. The same holds
for the maps restricted along a homomorphism of groups. -/
theorem exists_restrictGroup_comp_iso {F X K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) X}
    {A' : CoherentGroupPresheafAction (yonedaGrp.obj T) F}
    {B' : CoherentGroupPresheafAction (yonedaGrp.obj T) X}
    (hA : A' = A.restrictGroup (yonedaGrp.map ρ)) (hB : B' = B.restrictGroup (yonedaGrp.map ρ))
    {α : A.action ⟶ B.action} {q : A.action ⟶ Drop(G).comp K} {q' : B.action ⟶ Drop(G).comp K'}
    {d : K ⟶ K'} (θ : q ≫ Drop(G).whiskerLeft d ≅ α ≫ q') {α' : A'.action ⟶ B'.action}
    (hα : HEq α' (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) α)) :
    ∃ (r : A'.action ⟶ Drop(T).comp K) (r' : B'.action ⟶ Drop(T).comp K'),
      HEq r (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A' := trivialCoherentAction (yonedaGrp.obj G) K) q) ∧
      HEq r' (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A' := trivialCoherentAction (yonedaGrp.obj G) K') q') ∧
      HEq (One(T).whiskerLeft r) (One(G).whiskerLeft q) ∧
      HEq (One(T).whiskerLeft r') (One(G).whiskerLeft q') ∧
      Nonempty (r ≫ Drop(T).whiskerLeft d ≅ α' ≫ r') := by
  subst hA hB
  let R := (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor
  have hK : ∀ K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1},
      Drop(T).comp K = R.comp (Drop(G).comp K) := fun K =>
    (congrArg (·.action) (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) K)).symm
  obtain ⟨r, r', hr, hr', hi⟩ := exists_precomp_iso R (A₁' := (A.restrictGroup (yonedaGrp.map ρ)).action)
    (A₂' := (B.restrictGroup (yonedaGrp.map ρ)).action) rfl rfl (hK K) (hK K') θ
    (hα.trans (heq_of_eq (CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft _ α)))
    (d' := Drop(T).whiskerLeft d)
    (strongTrans_heq_of_components (hK K) (hK K') (fun _ => HEq.rfl) (fun _ => HEq.rfl))
  have h := CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
    (A' := trivialCoherentAction (yonedaGrp.obj G) K) q
  have h' := CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
    (A' := trivialCoherentAction (yonedaGrp.obj G) K') q'
  exact ⟨r, r', hr.trans (heq_of_eq h.symm), hr'.trans (heq_of_eq h'.symm),
    CoherentGroupPresheafAction.restrictGroupHom_singleObjSection_heq_of_heq
      (A' := trivialCoherentAction (yonedaGrp.obj G) K) (yonedaGrp.map ρ) q (hK K) (hr.trans (heq_of_eq h.symm)),
    CoherentGroupPresheafAction.restrictGroupHom_singleObjSection_heq_of_heq
      (A' := trivialCoherentAction (yonedaGrp.obj G) K') (yonedaGrp.map ρ) q' (hK K') (hr'.trans (heq_of_eq h'.symm)), hi⟩

end HodgeAtoms
