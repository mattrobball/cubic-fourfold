module
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Mon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

local notation "F(" f "," V ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

set_option backward.isDefEq.respectTransparency false in
/-- A map to an action product whose group coordinate is the unit of the group still has
the unit as group coordinate after a change of group along a homomorphism: at every point
the group coordinate is fixed by the structure map followed by the unit. -/
theorem bigJFixed_change_group_unit {S : Scheme.{u}} {G T : Over S} [MonObj G] [MonObj T]
    (ρ : G ⟶ T) [IsMonHom ρ] {Y Q : StackOver S}
    (w : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G Y).X)
    (hw : w.vcomp (actFst (G := G) Y.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G)).left))
    (V : Scheme.{u}) (x : Q.X.toSchPseudofunctor.obj ⟨op V⟩) :
    (F(w.vcomp (groupSchemeActionProductChangeGroup ρ Y),⟨op V⟩).obj x).fst.down.as =
      (F(w.vcomp (groupSchemeActionProductChangeGroup ρ Y),⟨op V⟩).obj x).fst.down.as ≫
        T.hom ≫ (MonObj.one (X := T)).left := by
  have aux : ∀ {X Z : Scheme.{u}} (f : X ⟶ Z)
      (a : (schemeStack X).toSchPseudofunctor.obj ⟨op V⟩),
      (F(schemeStackMap f,⟨op V⟩).obj a).down.as = a.down.as ≫ f := by
    intro X Z f a
    rw [schemeStackMap_def]
    rfl
  have aux2 : ∀ {A B C : Scheme.{u}} (b : A ⟶ B) (o : B ⟶ C) (p : C ⟶ B),
      o ≫ p = 𝟙 B → b ≫ o = (b ≫ o) ≫ p ≫ o := by
    intro A B C b o p h
    rw [Category.assoc, reassoc_of% h]
  have h1 : F((groupSchemeActionProductChangeGroup ρ Y).vcomp (actFst (G := T) Y.toBase),⟨op V⟩).obj
      (F(w,⟨op V⟩).obj x) =
      F((actFst (G := G) Y.toBase).vcomp (schemeStackMap ρ.left),⟨op V⟩).obj
        (F(w,⟨op V⟩).obj x) :=
    congrArg (fun k => F(k,⟨op V⟩).obj (F(w,⟨op V⟩).obj x))
      (groupSchemeActionProductChangeGroup_fst ρ Y)
  have h2 : F(w.vcomp (actFst (G := G) Y.toBase),⟨op V⟩).obj x =
      F(Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G)).left),⟨op V⟩).obj x :=
    congrArg (fun k => F(k,⟨op V⟩).obj x) hw
  have hρ : (MonObj.one (X := G)).left ≫ ρ.left = (MonObj.one (X := T)).left := by
    rw [← Over.comp_left, IsMonHom.one_hom]
  have hT : (MonObj.one (X := T)).left ≫ T.hom = 𝟙 S := Over.w (MonObj.one (X := T))
  have hy : (F(w.vcomp (groupSchemeActionProductChangeGroup ρ Y),⟨op V⟩).obj x).fst.down.as =
      (F(Q.toBase,⟨op V⟩).obj x).down.as ≫ (MonObj.one (X := T)).left :=
    (congrArg (fun z => z.down.as) h1).trans ((aux ρ.left _).trans
      ((congrArg (fun z => z.down.as ≫ ρ.left) h2).trans
        ((congrArg (fun k => k ≫ ρ.left) (aux (MonObj.one (X := G)).left _)).trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun k => (F(Q.toBase,⟨op V⟩).obj x).down.as ≫ k) hρ)))))
  exact hy.trans ((aux2 _ _ T.hom hT).trans
    (congrArg (fun k => k ≫ T.hom ≫ (MonObj.one (X := T)).left) hy.symm))

end HodgeAtoms.Stack
