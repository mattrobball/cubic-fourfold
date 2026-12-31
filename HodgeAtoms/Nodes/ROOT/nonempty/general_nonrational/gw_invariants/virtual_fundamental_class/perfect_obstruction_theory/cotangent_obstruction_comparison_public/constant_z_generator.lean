module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.AB
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.constant_z_section

public section

open CategoryTheory MonoidalCategory

universe w

namespace HodgeAtoms.Stack

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- A global generator of the constant integer sheaf, with its computation
rule on the presheaf side of the sheafification adjunction. -/
@[blueprint "HodgeAtoms.Stack.constantZGenerator_exists"]
theorem constantZGenerator_exists
    {C : Type w} [Category.{w} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}] :
    let P := (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))
    let Z := (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ))
    let U := sheafCompose J (forget AddCommGrpCat.{w})
    ∃ s : 𝟙_ (Sheaf J (Type w)) ⟶ U.obj Z, ∀ M : Sheaf J AddCommGrpCat.{w},
      Function.Bijective (fun a : Z ⟶ M => s ≫ U.map a) ∧
      ∀ (a : Z ⟶ M) (V : Cᵒᵖ), (s ≫ U.map a).hom.app V PUnit.unit =
        (((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv P M a).app V) (ULift.up 1) := by
  intro P Z U
  obtain ⟨e, he⟩ := constantZSectionEquiv_exists J
  let s := e Z (𝟙 Z)
  refine ⟨s, fun M => ?_⟩
  have hs (a : Z ⟶ M) : s ≫ U.map a = e M a := by
    ext V x
    change (a.hom.app V) ((e Z (𝟙 Z)).hom.app V PUnit.unit) = (e M a).hom.app V PUnit.unit
    rw [he, he]
    have h := (sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv_naturality_right
      (X := P) (𝟙 Z) a
    erw [Category.id_comp a] at h
    exact congrArg (fun m : P ⟶ M.obj => m.app V (ULift.up 1)) h.symm
  constructor
  · rw [show (fun a => s ≫ U.map a) = (e M : _ → _) from funext hs]
    exact (e M).bijective
  · intro a V
    rw [hs]
    exact he M a V

end HodgeAtoms.Stack
