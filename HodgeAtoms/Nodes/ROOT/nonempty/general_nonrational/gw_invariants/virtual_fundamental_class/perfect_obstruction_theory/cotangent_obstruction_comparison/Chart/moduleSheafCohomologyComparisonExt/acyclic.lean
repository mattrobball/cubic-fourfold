module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
import StacksFrontier.CategoryTheory.Sites.Cohomology.ObjectSections.DerivedSectionsVanishing
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf

/-- The underlying abelian sheaf of an injective sheaf of `R`-modules has vanishing positive-degree
`Ext` out of the constant sheaf of integers, computed against sectionwise torsion-free
coefficients. -/
theorem moduleSheafCohomologyComparison_acyclic
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    (I : SheafOfModules.{v} R) [Injective I] (n : ℕ)
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    (e : Abelian.Ext.{v}
      ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
      ((SheafOfModules.toSheaf.{v} R).obj I) (n + 1)) : e = 0 := by
  let Z : AddCommGrpCat.{v} := AddCommGrpCat.of (ULift.{v} ℤ)
  let X : Sheaf J AddCommGrpCat.{v} := (constantSheaf J AddCommGrpCat.{v}).obj Z
  have hZ : ∀ U, Module.IsTorsionFree ℤ (((Functor.const Cᵒᵖ).obj Z).obj U) := by
    intro U
    change Module.IsTorsionFree ℤ (ULift.{v} ℤ)
    exact Function.Injective.moduleIsTorsionFree (R := ℤ) ULift.down
      (fun a b h => ULift.ext h) (fun r m => ULift.smul_down m r)
  have hX : ∀ U, Module.IsTorsionFree ℤ (X.obj.obj U) := by
    intro U
    exact Stacks.ModuleSheafCohomology.isTorsionFree_sheafify J
      ((Functor.const Cᵒᵖ).obj Z) hZ U
  exact Stacks.Cohomology.ObjectSections.ext_eq_zero_of_isTorsionFree J R I X hX n e

end HodgeAtoms.Stack
