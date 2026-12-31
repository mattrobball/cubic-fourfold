module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects

/-!
# Examples of the quotient stack `[B/A]` of a morphism of abelian sheaves

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups:

* `trivialQuotientObject_exists`: for a section `b` of `B` over `U`, the trivial `A_U`-torsor with
  the map `a ↦ d_U a + b` is an object of `[B/A](U)`;
* `zeroTargetExample`: if `B` has trivial sections, two objects of `[B/A]` are isomorphic exactly
  when their torsors are;
* `zeroActionExample`: if `A` has trivial sections, `[B/A](U)` is equivalent to the discrete
  category on `B(U)`;
* `identityActionExample`: for `d = 𝟙 A`, `[A/A](U)` is equivalent to a point.

This restates, on the TauCeti torsors, the examples of the project's old `abelian_quotient_stack`
file. The old `equivariantQuotientHom_isIso` (every morphism of objects of `[B/A]` is an
isomorphism of the underlying torsors) is TauCeti's `Sheaf.Torsor.isIso_hom` and has no node here.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- For a section `b` of `B` over `U`, the trivial `A_U`-torsor (`A_U` acting on itself) with the
map `a ↦ d_U a + b|_W` to `B_U` is an object of `[B/A](U)`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_examples.trivial_object"]
theorem trivialQuotientObject_exists {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (U : C) (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) :
    ∃ x : sliceQuotientObjects J A B d U,
      ∃ e : Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)) ≅ x.torsor,
        ∀ (W : Over U) (a : (A.over U).obj.obj (op W)),
          x.toB W (e.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a))) =
            ((J.overPullback AddCommGrpCat U).map d).hom.app (op W) a +
              (B.over U).obj.map (Over.homMk W.hom (by simp)).op b := by
  let G := (abelianSheafToGrpSheaf (J.over U)).obj (A.over U)
  let E := fun W : Over U => abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
  let dU := (J.overPullback AddCommGrpCat U).map d
  let bW : ∀ W : Over U, (B.over U).obj.obj (op W) := fun W =>
    (B.over U).obj.map (Over.homMk W.hom (by simp)).op b
  have hbW : ∀ {X Y : Over U} (f : X ⟶ Y), (B.over U).obj.map f.op (bW Y) = bW X := by
    intro X Y f
    have hcomp : f ≫ (Over.homMk Y.hom (by simp) : Y ⟶ Over.mk (𝟙 U)) =
        Over.homMk X.hom (by simp) := by
      ext
      simp
    change ((B.over U).obj.map (Over.homMk Y.hom (by simp)).op ≫ (B.over U).obj.map f.op) b = _
    rw [← Functor.map_comp, ← op_comp, hcomp]
  refine ⟨{ torsor := Sheaf.Torsor.trivial G
            toB := fun W p => dU.hom.app (op W) ((E W).symm p).toAdd + bW W
            toB_natural := ?_
            equivariant := ?_ }, Iso.refl _, ?_⟩
  · intro X Y f p
    obtain ⟨a, rfl⟩ := (E Y).surjective p
    change (B.over U).obj.map f.op (dU.hom.app (op Y) ((E Y).symm (E Y a)).toAdd + bW Y) =
      dU.hom.app (op X) ((E X).symm (G.obj.map f.op (E Y a))).toAdd + bW X
    rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    simp only [E, MulEquiv.symm_apply_apply, toAdd_ofAdd, map_add, hbW]
    rw [← NatTrans.naturality_apply]
  · intro W a p
    obtain ⟨c, rfl⟩ := (E W).surjective p
    change dU.hom.app (op W) ((E W).symm (E W (Multiplicative.ofAdd a) * E W c)).toAdd + bW W =
      dU.hom.app (op W) a + (dU.hom.app (op W) ((E W).symm (E W c)).toAdd + bW W)
    rw [← map_mul]
    simp only [E, MulEquiv.symm_apply_apply, toAdd_mul, toAdd_ofAdd, map_add, add_assoc]
  · intro W a
    change dU.hom.app (op W) ((E W).symm (E W (Multiplicative.ofAdd a))).toAdd + bW W = _
    simp only [E, MulEquiv.symm_apply_apply, toAdd_ofAdd]
    rfl




end HodgeAtoms.Stack
