module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u







universe v











/-- The slice-change equivalence between quotient stacks implements restriction of
translation torsors on objects, maps to the cone sheaf, group actions, arrows,
and test-site restrictions. -/
structure NormalChangeSliceModel {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {q' q : C} (k : q' ⟶ q)
    {A B : Sheaf (J.over q) AddCommGrpCat.{sheafLevel}} (d : A ⟶ B)
    {Ap Bp : Sheaf (J.over q') AddCommGrpCat.{sheafLevel}} (dp : Ap ⟶ Bp)
    (groupIso : Ap.obj ≅ (Over.map k).op ⋙ A.obj)
    (coneIso : Bp.obj ≅ (Over.map k).op ⋙ B.obj)
    (changeSlice : abelianQuotientStack (J.over q') Ap Bp dp ⟶
      (Over.map k).op.toPseudofunctor.comp (abelianQuotientStack (J.over q) A B d)) where
  sections : ∀ (V : Over q') (x : (abelianQuotientStack (J.over q') Ap Bp dp).obj ⟨op V⟩),
    let y := (changeSlice.app ⟨op V⟩).toFunctor.obj x
    x.torsor.sheaf.obj ≅ (Over.post (Over.map k)).op ⋙ y.torsor.sheaf.obj
  overCone : ∀ (V : Over q') (x : (abelianQuotientStack (J.over q') Ap Bp dp).obj ⟨op V⟩)
      (W : Over V) (e : x.torsor.sheaf.obj.obj (op W)),
    let y := (changeSlice.app ⟨op V⟩).toFunctor.obj x
    coneIso.hom.app (op W.left) (x.toB W e) =
      y.toB ((Over.post (Over.map k)).obj W) ((sections V x).hom.app (op W) e)
  equivariant : ∀ (V : Over q') (x : (abelianQuotientStack (J.over q') Ap Bp dp).obj ⟨op V⟩)
      (W : Over V) (a : Ap.obj.obj (op W.left)) (e : x.torsor.sheaf.obj.obj (op W)),
    let y := (changeSlice.app ⟨op V⟩).toFunctor.obj x
    let actX := @SMul.smul _ _ (x.torsor.mulAction (op W)).toSMul
    let actY := @SMul.smul _ _ (y.torsor.mulAction (op ((Over.post (Over.map k)).obj W))).toSMul
    (sections V x).hom.app (op W)
        (actX (abelianSheafToGrpSheafObjEquiv (Ap.over V) (op W) (Multiplicative.ofAdd a)) e) =
      actY (abelianSheafToGrpSheafObjEquiv (A.over ((Over.map k).obj V))
        (op ((Over.post (Over.map k)).obj W)) (Multiplicative.ofAdd (groupIso.hom.app (op W.left) a)))
        ((sections V x).hom.app (op W) e)
  naturality : ∀ (V : Over q')
      {x₁ x₂ : (abelianQuotientStack (J.over q') Ap Bp dp).obj ⟨op V⟩} (u : x₁ ⟶ x₂)
      (W : Over V) (e : x₁.torsor.sheaf.obj.obj (op W)),
    (sections V x₂).hom.app (op W) (u.toIso.hom.hom.hom.app (op W) e) =
      (((changeSlice.app ⟨op V⟩).toFunctor.map u).toIso.hom.hom.hom.app
        (op ((Over.post (Over.map k)).obj W))) ((sections V x₁).hom.app (op W) e)
  restriction : ∀ {V' V : Over q'} (f : V' ⟶ V)
      (x : (abelianQuotientStack (J.over q') Ap Bp dp).obj ⟨op V⟩)
      (W : Over V') (e : ((abelianQuotientStack (J.over q') Ap Bp dp).map f.op.toLoc).toFunctor.obj x
        |>.torsor.sheaf.obj.obj (op W)),
    let nat := (changeSlice.naturality f.op.toLoc).hom.toNatTrans.app x
    (nat.toIso.hom.hom.hom.app (op ((Over.post (Over.map k)).obj W)))
        ((sections V' _).hom.app (op W) e) =
      (sections V x).hom.app (op ((Over.map f).obj W)) e

end HodgeAtoms.Stack

