module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.HomologySequence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSigmaYoneda

public section

open CategoryTheory Opposite
open Stacks.SheafOfModules.SigmaYoneda

namespace HodgeAtoms.Stack

universe w

/-- Compute the snake boundary on a cycle admitting a sectionwise lift.
Evaluation at the site object need not be exact. -/
theorem sheafBoundary_lift_section {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {S : ShortComplex (CochainComplex (SheafOfModules.{w} R) ℤ)} (hS : S.ShortExact)
    (V : C) (x : (S.X₃.cycles (-1)).val.obj (op V))
    (y : (S.X₂.X (-1)).val.obj (op V)) (u : (S.X₁.cycles 0).val.obj (op V))
    (hy : (S.g.f (-1)).val.app (op V) y = (S.X₃.iCycles (-1)).val.app (op V) x)
    (hu : (S.X₁.iCycles 0 ≫ S.f.f 0).val.app (op V) u = (S.X₂.d (-1) 0).val.app (op V) y) :
    (S.X₃.homologyπ (-1) ≫ hS.δ (-1) 0 (by decide)).val.app (op V) x =
      (S.X₁.homologyπ 0).val.app (op V) u := by
  let W := fun _ : PUnit.{w+1} => V
  let a := (freeSigmaYonedaHomEquiv R W (S.X₃.cycles (-1))).symm (fun _ => x)
  let b := (freeSigmaYonedaHomEquiv R W (S.X₂.X (-1))).symm (fun _ => y)
  let c := (freeSigmaYonedaHomEquiv R W (S.X₁.cycles 0)).symm (fun _ => u)
  have h₂ : b ≫ S.g.f (-1) = a ≫ S.X₃.iCycles (-1) := by
    apply (freeSigmaYonedaHomEquiv R W _).injective
    funext i
    simp only [freeSigmaYonedaHomEquiv_comp, a, b, Equiv.apply_symm_apply]
    exact hy
  have h₁ : (c ≫ S.X₁.iCycles 0) ≫ S.f.f 0 = b ≫ S.X₂.d (-1) 0 := by
    rw [Category.assoc]
    apply (freeSigmaYonedaHomEquiv R W _).injective
    funext i
    simp only [freeSigmaYonedaHomEquiv_comp, b, c, Equiv.apply_symm_apply]
    exact hu
  have eq := hS.δ_eq (-1) 0 (by decide) (a ≫ S.X₃.iCycles (-1)) (by simp)
    b h₂ (c ≫ S.X₁.iCycles 0) h₁ _ rfl
  have hl (K : CochainComplex (SheafOfModules.{w} R) ℤ) (i j : ℤ) (h : (ComplexShape.up ℤ).next i = j)
      (t : freeSigmaYoneda R W ⟶ K.cycles i) (ht : (t ≫ K.iCycles i) ≫ K.d i j = 0) :
      K.liftCycles (t ≫ K.iCycles i) j h ht = t := by
    apply (cancel_mono (K.iCycles i)).mp
    simp
  rw [hl, hl] at eq
  have h := congrArg (fun f => freeSigmaYonedaHomEquiv R W _ f PUnit.unit) eq
  simp only [freeSigmaYonedaHomEquiv_comp, a, c, Equiv.apply_symm_apply] at h
  exact h

end HodgeAtoms.Stack
