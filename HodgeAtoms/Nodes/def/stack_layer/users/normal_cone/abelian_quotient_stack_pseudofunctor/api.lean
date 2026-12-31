module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackCompIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackIdIso
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor

/-!
# The quotient stack `[B/A]` of a morphism of abelian sheaves, as a pseudofunctor

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, the fibre of `[B/A]`
over `U` is the groupoid `sliceQuotientObjects J A B d U` of pairs `(P, f)` of a TauCeti torsor
`P` under `A_U` on the slice site `J.over U` and an equivariant map `f : P → B_U`. Restriction
along `g : V ⟶ U` is `GrothendieckTopology.overMapPullback` on the underlying sheaves, and the
identity and composition isomorphisms are `GrothendieckTopology.overMapPullbackId` and
`GrothendieckTopology.overMapPullbackComp`, whose coherence laws are Mathlib's
`overMapPullback_assoc`, `overMapPullback_comp_id` and `overMapPullback_id_comp`.

This restates, on the TauCeti torsors, the pseudofunctor part of the project's old
`abelian_quotient_stack` file (whose torsors were the project's own `SheafTorsor`).
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

section Pullback

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)






open Bicategory in
/-- The composition isomorphism for `(f, 𝟙)`, the identity isomorphism and the right unitor
compose to the canonical identification: the right unit law of a pseudofunctor for `[B/A]`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.coherence_right_unit"]
theorem QuotientObject.pullback_right_unit {b₀ b₁ : Cᵒᵖ} (f : b₀ ⟶ b₁) :
    (Cat.Hom.isoMk (QuotientObject.pullbackCompIso J A B d (𝟙 b₁).unop f.unop)).hom ≫
      (QuotientObject.pullbackFunctor J A B d f.unop).toCatHom ◁
          (Cat.Hom.isoMk (QuotientObject.pullbackIdIso J A B d b₁.unop)).hom ≫
        (ρ_ (QuotientObject.pullbackFunctor J A B d f.unop).toCatHom).hom =
      eqToHom (by simp) := by
  have hcomp : ∀ {U : C} {y z w : sliceQuotientObjects J A B d U} (f : y ⟶ z) (g : z ⟶ w),
      (QuotientIso.toIso (f ≫ g)).hom.hom =
        (QuotientIso.toIso f).hom.hom ≫ (QuotientIso.toIso g).hom.hom := fun _ _ => rfl
  have hCompHom : ∀ {U W₀ V : C} (a : V ⟶ W₀) (b : W₀ ⟶ U) (y : sliceQuotientObjects J A B d U),
      (QuotientIso.toIso ((QuotientObject.pullbackCompIso J A B d a b).hom.app y)).hom.hom =
        (J.overMapPullbackComp (Type w) a b).inv.app y.torsor.sheaf := fun _ _ _ => rfl
  have hcongr : ∀ {U V : C} {g₁ g₂ : V ⟶ U} (hg : g₁ = g₂)
      (e : (QuotientObject.pullbackFunctor J A B d g₁).toCatHom =
        (QuotientObject.pullbackFunctor J A B d g₂).toCatHom)
      (y : sliceQuotientObjects J A B d U),
      (QuotientIso.toIso ((eqToHom e).toNatTrans.app y)).hom.hom =
        (J.overMapPullbackCongr (Type w) hg).hom.app y.torsor.sheaf := by
    intro U V g₁ g₂ hg e y
    subst hg
    simp [GrothendieckTopology.overMapPullbackCongr_eq_eqToIso]
    rfl
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.hom_ext
  rw [hcongr (by simp)]
  simp [hcomp, hCompHom]
  have key := NatTrans.congr_app
    (J.overMapPullback_id_comp (Type w) f.unop) x.torsor.sheaf
  simp at key
  exact key

end Pullback


/-- The sheaf morphism underlying the image of a quotient-object morphism under restriction is
the restriction of its underlying sheaf morphism. -/
@[blueprint "abelian_quotient_stack_pullback_map_hom"]
theorem QuotientObject.pullbackFunctor_map_hom
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) {U V : C} (g : V ⟶ U)
    {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y) :
    ((QuotientObject.pullbackFunctor J A B d g).map f).toIso.hom.hom =
      (J.overMapPullback (Type w) g).map f.toIso.hom.hom := by
  rfl

end HodgeAtoms.Stack
