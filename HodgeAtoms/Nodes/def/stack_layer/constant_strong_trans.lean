module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.AlgebraicGeometry.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.classifying_map

/-!
# Constant morphisms of pseudofunctors on a slice
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- Any pseudofunctor maps to a pseudofunctor whose fibres are nonempty with exactly one arrow
between any two objects. -/
theorem nonempty_strongTrans_of_unique_hom {K : Type*} [Category* K]
    (P D : LocallyDiscrete K ⥤ᵖ Cat) (hne : ∀ k, Nonempty (D.obj k))
    (hD : ∀ k (a b : D.obj k), Nonempty (Unique (a ⟶ b))) : Nonempty (P.StrongTrans D) := by
  have hsub (k) (a b : D.obj k) : Subsingleton (a ⟶ b) := (hD k a b).some.instSubsingleton
  let o (k) : D.obj k := (hne k).some
  let i (k) (a b : D.obj k) : a ≅ b :=
    ⟨(hD k a b).some.default, (hD k b a).some.default, (hsub k _ _).elim _ _, (hsub k _ _).elim _ _⟩
  exact ⟨
    { app k := Functor.toCatHom
        { obj _ := o k
          map _ := 𝟙 _
          map_id _ := rfl
          map_comp _ _ := (hsub k _ _).elim _ _ }
      naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents (fun _ => i b _ _)
        (fun _ => (hsub b _ _).elim _ _))
      naturality_naturality {a b _ _} _ := by ext; exact (hsub b _ _).elim _ _
      naturality_id a := by ext; exact (hsub a _ _).elim _ _
      naturality_comp {a b c} _ _ := by ext; exact (hsub c _ _).elim _ _ }⟩

/-- An object of a pseudofunctor over the base of a slice gives the constant morphism to it from
any other pseudofunctor: its values are the restrictions of that object. -/
theorem exists_constant_strongTrans {S : Scheme.{0}}
    (P M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}) (ξ : M.obj ⟨op (Over.mk (𝟙 S))⟩) :
    ∃ d : P.StrongTrans M, ∀ (k : LocallyDiscrete (Over S)ᵒᵖ) (x : P.obj k)
      (g : k.as.unop ⟶ Over.mk (𝟙 S)),
      Nonempty ((d.app k).toFunctor.obj x ≅
        (M.map (show (⟨op (Over.mk (𝟙 S))⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶ k from
          g.op.toLoc)).toFunctor.obj ξ) := by
  obtain ⟨cl, ⟨e⟩⟩ := exists_classifying_strongTrans.{w, 0, 1, 0} M (Over.mk (𝟙 S)) ξ
  let D := (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk (𝟙 S)))).comp
    catULift.{w}
  have hu (k) (a b : D.obj k) : Nonempty (Unique (a ⟶ b)) := by
    refine ⟨⟨⟨ULift.up (CategoryTheory.Pseudofunctor.ofPresheaf.isoMk
      (Over.mkIdTerminal.hom_ext _ _)).hom⟩, fun f => ?_⟩⟩
    exact congrArg ULift.up (Subsingleton.elim f.down _)
  obtain ⟨p⟩ := nonempty_strongTrans_of_unique_hom P D
    (fun k => ⟨ULiftHom.objUp.{1, 0} ⟨⟨Over.mkIdTerminal.from k.as.unop⟩⟩⟩) hu
  refine ⟨p.vcomp cl, fun k x g => ?_⟩
  let f : (⟨op (Over.mk (𝟙 S))⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶ k := g.op.toLoc
  let o : D.obj ⟨op (Over.mk (𝟙 S))⟩ := ULiftHom.objUp.{1, 0} ⟨⟨𝟙 (Over.mk (𝟙 S))⟩⟩
  let a := (p.app k).toFunctor.obj x
  let i : a ≅ (D.map f).toFunctor.obj o :=
    ⟨(hu k _ _).some.default, (hu k _ _).some.default,
      (hu k _ _).some.instSubsingleton.elim _ _, (hu k _ _).some.instSubsingleton.elim _ _⟩
  exact ⟨(cl.app k).toFunctor.mapIso i ≪≫
    (Cat.Hom.toNatIso (cl.naturality f)).app o ≪≫ (M.map f).toFunctor.mapIso e⟩

end HodgeAtoms.Stack
