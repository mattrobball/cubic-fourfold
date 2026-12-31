module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackCompIso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackIdIso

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
/-- The composition isomorphisms of `[B/A]` satisfy the associativity law of a pseudofunctor. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.coherence_associativity"]
theorem QuotientObject.pullback_associativity {b₀ b₁ b₂ b₃ : Cᵒᵖ}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) :
    (Cat.Hom.isoMk (QuotientObject.pullbackCompIso J A B d h.unop (f ≫ g).unop)).hom ≫
      (Cat.Hom.isoMk (QuotientObject.pullbackCompIso J A B d g.unop f.unop)).hom ▷
          (QuotientObject.pullbackFunctor J A B d h.unop).toCatHom ≫
        (α_ (QuotientObject.pullbackFunctor J A B d f.unop).toCatHom
          (QuotientObject.pullbackFunctor J A B d g.unop).toCatHom
          (QuotientObject.pullbackFunctor J A B d h.unop).toCatHom).hom ≫
          (QuotientObject.pullbackFunctor J A B d f.unop).toCatHom ◁
              (Cat.Hom.isoMk (QuotientObject.pullbackCompIso J A B d h.unop g.unop)).inv ≫
            (Cat.Hom.isoMk (QuotientObject.pullbackCompIso J A B d (g ≫ h).unop f.unop)).inv =
      eqToHom (by simp) := by
  have hcomp : ∀ {U : C} {y z w : sliceQuotientObjects J A B d U} (f : y ⟶ z) (g : z ⟶ w),
      (QuotientIso.toIso (f ≫ g)).hom.hom =
        (QuotientIso.toIso f).hom.hom ≫ (QuotientIso.toIso g).hom.hom := fun _ _ => rfl
  have hmap : ∀ {U V : C} (g : V ⟶ U) {y z : sliceQuotientObjects J A B d U} (f : y ⟶ z),
      (QuotientIso.toIso ((QuotientObject.pullbackFunctor J A B d g).map f)).hom.hom =
        (J.overMapPullback (Type w) g).map (QuotientIso.toIso f).hom.hom := by
    intros
    rfl
  have hIdHom : ∀ (U : C) (y : sliceQuotientObjects J A B d U),
      (QuotientIso.toIso ((QuotientObject.pullbackIdIso J A B d U).hom.app y)).hom.hom =
        (J.overMapPullbackId (Type w) U).hom.app y.torsor.sheaf := fun _ _ => rfl
  have hCompHom : ∀ {U W₀ V : C} (a : V ⟶ W₀) (b : W₀ ⟶ U) (y : sliceQuotientObjects J A B d U),
      (QuotientIso.toIso ((QuotientObject.pullbackCompIso J A B d a b).hom.app y)).hom.hom =
        (J.overMapPullbackComp (Type w) a b).inv.app y.torsor.sheaf := fun _ _ _ => rfl
  have hCompInv : ∀ {U W₀ V : C} (a : V ⟶ W₀) (b : W₀ ⟶ U) (y : sliceQuotientObjects J A B d U),
      (QuotientIso.toIso ((QuotientObject.pullbackCompIso J A B d a b).inv.app y)).hom.hom =
        (J.overMapPullbackComp (Type w) a b).hom.app y.torsor.sheaf := by
    intro U W₀ V a b y
    have h1 := congrArg (fun k => (QuotientIso.toIso k).hom.hom)
      ((QuotientObject.pullbackCompIso J A B d a b).hom_inv_id_app y)
    change (J.overMapPullbackComp (Type w) a b).inv.app y.torsor.sheaf ≫ _ = 𝟙 _ at h1
    refine (cancel_epi ((J.overMapPullbackComp (Type w) a b).inv.app y.torsor.sheaf)).1 ?_
    exact h1.trans ((J.overMapPullbackComp (Type w) a b).inv_hom_id_app y.torsor.sheaf).symm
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
  simp [hcomp, hmap, hCompHom, hCompInv]
  have key := NatTrans.congr_app
    (J.overMapPullback_assoc (Type w) h.unop g.unop f.unop) x.torsor.sheaf
  simp at key
  exact key



end Pullback


end HodgeAtoms.Stack
