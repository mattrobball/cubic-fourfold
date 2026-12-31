module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack












/-- Naturality of scalar comparison on the common test site of two charts,
using the restriction maps of each of the given Picard actions. -/
def normalPicardScalarIsoNatural {D : Type*} [Category* D]
    {P Q : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat} (R : Dᵒᵖ ⥤ CommRingCat)
    (F : P ⟶ Q)
    (actP : ∀ (V : D), R.obj (op V) → P.obj ⟨op V⟩ ⥤ P.obj ⟨op V⟩)
    (actQ : ∀ (V : D), R.obj (op V) → Q.obj ⟨op V⟩ ⥤ Q.obj ⟨op V⟩)
    (pRes : ∀ {V W : D} (f : W ⟶ V) (s : R.obj (op V)),
      actP V s ⋙ (P.map f.op.toLoc).toFunctor ≅
        (P.map f.op.toLoc).toFunctor ⋙ actP W (R.map f.op s))
    (qRes : ∀ {V W : D} (f : W ⟶ V) (s : R.obj (op V)),
      actQ V s ⋙ (Q.map f.op.toLoc).toFunctor ≅
        (Q.map f.op.toLoc).toFunctor ⋙ actQ W (R.map f.op s))
    (χ : ∀ (V : D) (s : R.obj (op V)),
      actP V s ⋙ (F.app ⟨op V⟩).toFunctor ≅ (F.app ⟨op V⟩).toFunctor ⋙ actQ V s) : Prop :=
  ∀ {V W : D} (f : W ⟶ V) (s : R.obj (op V)) (x : P.obj ⟨op V⟩),
    let u := (F.naturality f.op.toLoc).hom.toNatTrans
    let r := R.map f.op s
    let F₀ := (F.app ⟨op V⟩).toFunctor
    let F₁ := (F.app ⟨op W⟩).toFunctor
    F₁.map ((pRes f s).hom.app x) ≫
        (χ W r).hom.app ((P.map f.op.toLoc).toFunctor.obj x) ≫ (actQ W r).map (u.app x) =
      u.app ((actP V s).obj x) ≫
        (Q.map f.op.toLoc).toFunctor.map ((χ V s).hom.app x) ≫ (qRes f s).hom.app (F₀.obj x)



end HodgeAtoms.Stack
