module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.act
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.ofAdditiveAction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_examples_public.trivialQuotientObject_exists

/-!
# The quotient stack `[B/A]` of a homomorphism of abelian sheaves

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, the fibre of
`[B/A]` over `U` is the groupoid of pairs `(P, f)` of an `A_U`-torsor `P` on the slice site
`J.over U` and an `A_U`-equivariant map `f : P ⟶ B_U`. Restriction along `g : V ⟶ U` is
`GrothendieckTopology.overMapPullback` on carriers, and the identity and composition
isomorphisms are `GrothendieckTopology.overMapPullbackId` and
`GrothendieckTopology.overMapPullbackComp`, as in `GrothendieckTopology.pseudofunctorOver`.
-/

@[expose] public section

universe v u
open CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false


/-- Compatibility name for a torsor under the group sheaf underlying an additive sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack.site_torsor"]
abbrev SheafTorsor {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A : Sheaf J AddCommGrpCat.{max u v}) :=
  CategoryTheory.Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A)

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A : Sheaf J AddCommGrpCat.{max u v}}


theorem act_natural (P : Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A))
    {X Y : C} (f : X ⟶ Y) (a : A.obj.obj (op Y)) (p : P.sheaf.obj.obj (op Y)) :
    P.sheaf.obj.map f.op (P.act Y a p) = P.act X (A.obj.map f.op a) (P.sheaf.obj.map f.op p) := by
  dsimp only [act]
  rw [P.map_smul, CategoryTheory.abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
  rfl

theorem act_zero (P : Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A))
    (X : C) (p : P.sheaf.obj.obj (op X)) : P.act X 0 p = p := by
  dsimp only [act]
  rw [ofAdd_zero, map_one, one_smul]

theorem act_add (P : Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A))
    (X : C) (a b : A.obj.obj (op X)) (p : P.sheaf.obj.obj (op X)) :
    P.act X (a + b) p = P.act X a (P.act X b p) := by
  dsimp only [act]
  rw [ofAdd_add, map_mul, mul_smul]

theorem free (P : Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A))
    (X : C) (a : A.obj.obj (op X)) (p : P.sheaf.obj.obj (op X)) (h : P.act X a p = p) :
    a = 0 := by
  have ha := P.smul_left_injective p
    (a₁ := CategoryTheory.abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a)) (a₂ := 1)
    (by simpa using h)
  rw [← map_one (CategoryTheory.abelianSheafToGrpSheafObjEquiv A (op X))] at ha
  exact Multiplicative.ofAdd.injective ((CategoryTheory.abelianSheafToGrpSheafObjEquiv A (op X)).injective ha)

theorem exists_unique_diff (P : Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A))
    (X : C) (p q : P.sheaf.obj.obj (op X)) :
    ∃! a : A.obj.obj (op X), P.act X a p = q := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (((CategoryTheory.abelianSheafToGrpSheaf J).obj A).obj.obj (op X)) p q
  obtain ⟨b, rfl⟩ := (CategoryTheory.abelianSheafToGrpSheafObjEquiv A (op X)).surjective g
  refine ⟨b.toAdd, ?_, ?_⟩
  · simpa only [act, ofAdd_toAdd] using hg
  · intro a ha
    apply Multiplicative.ofAdd.injective
    rw [ofAdd_toAdd]
    apply (CategoryTheory.abelianSheafToGrpSheafObjEquiv A (op X)).injective
    apply P.smul_left_injective p
    exact ha.trans hg.symm

theorem locally_transitive (P : Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A))
    (X : C) (p q : P.sheaf.obj.obj (op X)) :
    ∃ S : Sieve X, S ∈ J X ∧ ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
      ∃ a : A.obj.obj (op Y), P.act Y a (P.sheaf.obj.map f.op p) = P.sheaf.obj.map f.op q := by
  obtain ⟨a, ha, _⟩ := P.exists_unique_diff X p q
  refine ⟨⊤, J.top_mem _, fun Y f _ => ⟨A.obj.map f.op a, ?_⟩⟩
  rw [← ha]
  exact (P.act_natural f a p).symm

theorem locally_nonempty (P : Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A)) (X : C) :
    ∃ S : Sieve X, S ∈ J X ∧ ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
      Nonempty (P.sheaf.obj.obj (op Y)) := by
  refine ⟨Sieve.ofObjects (fun U : {U : C // Nonempty (P.sheaf.obj.obj (op U))} ↦ U.1) X,
    P.coversTop X, fun Y f hf => ?_⟩
  obtain ⟨⟨U, ⟨s⟩⟩, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff _ f).1 hf
  exact ⟨P.sheaf.obj.map g.op s⟩

end CategoryTheory.Sheaf.Torsor

/-- The additive action of the constructed torsor is the input action. -/
theorem CategoryTheory.Sheaf.Torsor.ofAdditiveAction_act {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{max u v}}
    (carrier : Sheaf J (Type (max u v)))
    (act : ∀ X : C, A.obj.obj (op X) → carrier.obj.obj (op X) → carrier.obj.obj (op X))
    {act_natural act_zero act_add free locally_transitive locally_nonempty}
    (X : C) (a : A.obj.obj (op X)) (p : carrier.obj.obj (op X)) :
    (ofAdditiveAction carrier act act_natural act_zero act_add free locally_transitive
      locally_nonempty).act X a p = act X a p := by
  let e := CategoryTheory.abelianSheafToGrpSheafObjEquiv A (op X)
  change act X (e.symm (e (Multiplicative.ofAdd a))).toAdd p = act X a p
  rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]

/- The quotient objects and all groupoid and restriction operations come from the stack layer.
These aliases name its declarations and allow the additive torsor lemmas above to keep their
existing import path. -/

namespace QuotientObject


end QuotientObject

namespace SheafTorsor


end SheafTorsor

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack.trivial_object"]
theorem trivialQuotientObject_exists {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{max u v}) (d : A ⟶ B)
    (U : C) (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) :
    ∃ x : sliceQuotientObjects J A B d U,
      ∃ e : (sheafCompose (J.over U) (CategoryTheory.forget AddCommGrpCat)).obj (A.over U) ≅
          x.torsor.sheaf,
        (∀ (W : Over U) (a p : ((A.over U).obj.obj (op W) : Type _)),
          e.hom.hom.app (op W) (a + p) = x.torsor.act W a (e.hom.hom.app (op W) p)) ∧
        (∀ (W : Over U) (a : (A.over U).obj.obj (op W)),
          x.toB W (e.hom.hom.app (op W) a) =
            (((J.overPullback AddCommGrpCat U).map d).hom.app (op W) a :
              ((B.over U).obj.obj (op W) : Type _)) +
              ((B.over U).obj.map (Over.homMk W.hom (by simp)).op b :
                ((B.over U).obj.obj (op W) : Type _))) := by
  obtain ⟨x, e, he⟩ := HodgeAtoms.Stack.trivialQuotientObject_exists J A B d U b
  let G := (abelianSheafToGrpSheaf (J.over U)).obj (A.over U)
  let i : (sheafCompose (J.over U) (CategoryTheory.forget AddCommGrpCat)).obj (A.over U) ≅
      (Sheaf.Torsor.trivial G).sheaf :=
    ObjectProperty.isoMk _ <| NatIso.ofComponents
      (fun W => (abelianSheafToGrpSheafObjEquiv (A.over U) W).toEquiv.toIso) (by
        intro X Y f
        ext a
        exact (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over U) f a).symm)
  let j : (Sheaf.Torsor.trivial G).sheaf ≅ x.torsor.sheaf :=
    ⟨e.hom.hom, e.inv.hom, congrArg Sheaf.Torsor.Hom.hom e.hom_inv_id,
      congrArg Sheaf.Torsor.Hom.hom e.inv_hom_id⟩
  refine ⟨x, i ≪≫ j, ?_, he⟩
  intro W a p
  let E := abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
  change e.hom.hom.hom.app (op W) (E (Multiplicative.ofAdd (a + p))) =
    E (Multiplicative.ofAdd a) • e.hom.hom.hom.app (op W) (E (Multiplicative.ofAdd p))
  rw [show E (Multiplicative.ofAdd (a + p)) =
    E (Multiplicative.ofAdd a) * E (Multiplicative.ofAdd p) from map_mul E _ _]
  exact e.hom.map_smul _ _ _

end
