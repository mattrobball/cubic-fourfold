module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.exports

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

/-- Construct a library torsor from a free, locally transitive additive action. -/
def CategoryTheory.Sheaf.Torsor.ofAdditiveAction {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{max u v}}
    (carrier : Sheaf J (Type (max u v)))
    (act : ∀ X : C, A.obj.obj (op X) → carrier.obj.obj (op X) → carrier.obj.obj (op X))
    (act_natural : ∀ {X Y : C} (f : X ⟶ Y) (a : A.obj.obj (op Y)) (p : carrier.obj.obj (op Y)),
      carrier.obj.map f.op (act Y a p) =
        act X (A.obj.map f.op a) (carrier.obj.map f.op p))
    (act_zero : ∀ (X : C) (p : carrier.obj.obj (op X)), act X 0 p = p)
    (act_add : ∀ (X : C) (a b : A.obj.obj (op X)) (p : carrier.obj.obj (op X)),
      act X (a + b) p = act X a (act X b p))
    (free : ∀ (X : C) (a : A.obj.obj (op X)) (p : carrier.obj.obj (op X)),
      act X a p = p → a = 0)
    (locally_transitive : ∀ (X : C) (p q : carrier.obj.obj (op X)),
      ∃ S : Sieve X, S ∈ J X ∧
        ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
          ∃ a : A.obj.obj (op Y), act Y a (carrier.obj.map f.op p) = carrier.obj.map f.op q)
    (locally_nonempty : ∀ X : C,
      ∃ S : Sieve X, S ∈ J X ∧
        ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → Nonempty (carrier.obj.obj (op Y))) :
    Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A) := by
  have exists_unique_diff (X : C) (p q : carrier.obj.obj (op X)) :
      ∃! a : A.obj.obj (op X), act X a p = q := by
    classical
    have cancel (Y : C) (r : carrier.obj.obj (op Y)) (a b : A.obj.obj (op Y))
        (h : act Y a r = act Y b r) : a = b := by
      have hz : a - b = 0 := free Y (a - b) r (by
        rw [sub_eq_add_neg, add_comm, act_add, h, ← act_add, neg_add_cancel, act_zero])
      exact sub_eq_zero.mp hz
    obtain ⟨S, hS, hlocal⟩ := locally_transitive X p q
    let F := A.obj ⋙ forget AddCommGrpCat
    have hF : Presieve.IsSheaf J F := (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget J A.obj (forget AddCommGrpCat)).mp A.property)
    let t : Presieve.FamilyOfElements F S.arrows := fun Y f hf => Classical.choose (hlocal f hf)
    have ht (Y : C) (f : Y ⟶ X) (hf : S f) :
        act Y (t f hf) (carrier.obj.map f.op p) = carrier.obj.map f.op q :=
      Classical.choose_spec (hlocal f hf)
    have hcompatible : t.Compatible := (Presieve.compatible_iff_sieveCompatible t).mpr (by
      intro Y Z f g hf
      apply cancel Z (carrier.obj.map (g ≫ f).op p)
      change act Z (t (g ≫ f) (S.downward_closed hf g)) (carrier.obj.map (g ≫ f).op p) =
        act Z (A.obj.map g.op (t f hf)) (carrier.obj.map (g ≫ f).op p)
      rw [ht Z (g ≫ f) (S.downward_closed hf g)]
      have h := congrArg (carrier.obj.map g.op) (ht Y f hf)
      rw [act_natural] at h
      simpa only [F, op_comp, Functor.map_comp, comp_apply] using h.symm)
    obtain ⟨a, ha, _⟩ := hF S hS t hcompatible
    have hrestriction (Y : C) (f : Y ⟶ X) (hf : S f) : A.obj.map f.op a = t f hf := ha f hf
    have hap : act X a p = q := by
      apply ((isSheaf_iff_isSheaf_of_type _ _).mp carrier.property S hS).isSeparatedFor.ext
      intro Y f hf
      rw [act_natural, hrestriction Y f hf]
      exact ht Y f hf
    exact ⟨a, hap, fun b hb => cancel X p b a (hb.trans hap.symm)⟩
  exact {
    sheaf := carrier
    mulAction U :=
      { smul g p := act U.unop ((CategoryTheory.abelianSheafToGrpSheafObjEquiv A U).symm g).toAdd p
        one_smul p := by
          change act U.unop ((CategoryTheory.abelianSheafToGrpSheafObjEquiv A U).symm 1).toAdd p = p
          rw [map_one, toAdd_one]
          exact act_zero U.unop p
        mul_smul g h p := by
          change act U.unop ((CategoryTheory.abelianSheafToGrpSheafObjEquiv A U).symm (g * h)).toAdd p = _
          rw [map_mul, toAdd_mul]
          exact act_add U.unop _ _ p }
    map_smul U V f g p := by
      change carrier.obj.map f
          (act U.unop ((CategoryTheory.abelianSheafToGrpSheafObjEquiv A U).symm g).toAdd p) =
        act V.unop ((CategoryTheory.abelianSheafToGrpSheafObjEquiv A V).symm
          (((CategoryTheory.abelianSheafToGrpSheaf J).obj A).obj.map f g)).toAdd (carrier.obj.map f p)
      obtain ⟨a, rfl⟩ := (CategoryTheory.abelianSheafToGrpSheafObjEquiv A U).surjective g
      rw [CategoryTheory.abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, MulEquiv.symm_apply_apply,
        MulEquiv.symm_apply_apply, toAdd_ofAdd]
      exact act_natural f.unop _ p
    coversTop X := by
      obtain ⟨S, hS, hne⟩ := locally_nonempty X
      refine J.superset_covering ?_ hS
      intro Y f hf
      exact ⟨⟨Y, hne f hf⟩, ⟨𝟙 _⟩⟩
    bijective U := by
      refine ⟨fun ⟨a, p⟩ ⟨b, q⟩ h => ?_, fun ⟨q, p⟩ => ?_⟩
      · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
        have hab := (exists_unique_diff U.unop p
          (act U.unop ((CategoryTheory.abelianSheafToGrpSheafObjEquiv A U).symm a).toAdd p)).unique rfl
          h1.symm
        refine Prod.ext ?_ rfl
        exact (CategoryTheory.abelianSheafToGrpSheafObjEquiv A U).symm.injective
          (Multiplicative.toAdd.injective hab)
      · obtain ⟨a, ha, -⟩ := exists_unique_diff U.unop p q
        refine ⟨(CategoryTheory.abelianSheafToGrpSheafObjEquiv A U (Multiplicative.ofAdd a), p), Prod.ext ?_ rfl⟩
        change act U.unop ((CategoryTheory.abelianSheafToGrpSheafObjEquiv A U).symm
          (CategoryTheory.abelianSheafToGrpSheafObjEquiv A U (Multiplicative.ofAdd a))).toAdd p = q
        rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]
        exact ha }


namespace CategoryTheory.Sheaf.Torsor










end CategoryTheory.Sheaf.Torsor


/- The quotient objects and all groupoid and restriction operations come from the stack layer.
These aliases name its declarations and allow the additive torsor lemmas above to keep their
existing import path. -/

namespace QuotientObject


end QuotientObject

namespace SheafTorsor


end SheafTorsor


end
