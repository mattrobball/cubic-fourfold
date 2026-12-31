module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}






end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}



























/-- On each fibre, postcomposition on a pullback-closed full sub-pseudofunctor `P`, followed by
the hom-universe lift, leaves the forgetful strong transformation to source marked curves
strictly unchanged on objects and morphisms. -/
theorem forgetfulMorphismOn_postcomp_invariant (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : 𝒢.obj (op U)) (X : MarkedMapObject sY U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))
    (U : Over S) (g : 𝒢.obj (op U)) :
    let actP : P.fullsubcategory.obj ⟨op U⟩ ⥤ P.fullsubcategory.obj ⟨op U⟩ :=
      ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ markedMapPostcompAct A n U g)
        (fun X => hP U g X.obj X.property)
    let actP' : ULiftHom.{u + 1} (P.fullsubcategory.obj ⟨op U⟩) ⥤
        ULiftHom.{u + 1} (P.fullsubcategory.obj ⟨op U⟩) :=
      ULiftHom.down ⋙ actP ⋙ ULiftHom.up
    actP' ⋙ ((_root_.HodgeAtoms.Stack.forgetfulMorphismOn P).app ⟨op U⟩).toFunctor =
      ((_root_.HodgeAtoms.Stack.forgetfulMorphismOn P).app ⟨op U⟩).toFunctor := by
  intro actP actP'
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)



end ActionConstructions

end HodgeAtoms
