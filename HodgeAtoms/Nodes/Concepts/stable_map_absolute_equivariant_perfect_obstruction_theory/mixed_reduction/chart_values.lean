module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_target_values
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- The universal target is evaluation on the classified marked family,
in product coordinates for both prestable stacks. -/
def AbsoluteChartEvaluation (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (hG : ∀ V : (Over S₀)ᵒᵖ, IsGroupoid ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨V⟩))
    (hS : (degreeStableMapProperty Y n β).fullsubcategory.IsStack (Scheme.fppfTopology.over S₀))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (StackOver.ofSlice (degreeStableMapProperty Y n β).fullsubcategory hG hS).X B)
    (q : StackInGroupoids.Hom C B)
    (s : StackInGroupoids.Hom B (schemeStack S₀))
    (t : StackInGroupoids.Hom C (schemeStack S₀))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme)) : Prop :=
    let M := (StackOver.ofSlice (degreeStableMapProperty Y n β).fullsubcategory hG hS).X
    ∃ (b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
      (τ : ∀ x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck,
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (Y := B.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
          yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total),
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c,T].prod' fib[t,T]).IsEquivalence) ∧
        (∀ (x y : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck)
          (f : x ⟶ y),
          markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map (CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (Y := B.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b)).map f) ≫ (τ y).hom =
            (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap (degreeStableMapProperty Y n β)
              ((sliceExtensionTotalComparison
                (degreeStableMapProperty Y n β).fullsubcategory).map f))) ∧
        (∀ x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck,
          (τ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
            (MarkedCurveSections.familyOf (T := x.base)
              (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (Y := B.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).space.hom.hom) ∧
        (∀ (x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck)
          (i : Fin n),
          yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
              (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (Y := B.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ x).hom =
            yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) ∧
        (∀ (T : Scheme.{0})
          (A : M.toSchPseudofunctor.obj ⟨op T⟩)
          (x : C.toSchPseudofunctor.obj ⟨op T⟩) (j : fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj x),
          (fib[F,⟨op T⟩].obj ⟨A, x, j⟩).down.as =
            yoneda.preimage ((fib[c,⟨op T⟩].obj x).val.section_.hom ≫
              (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app x ≫
                fib[b,⟨op T⟩].map j.inv)).left.hom ≫ (τ ⟨T, A⟩).hom) ≫
              (show (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op T⟩
                from A).1.fiber.obj.of.obj.map ≫ pullback.fst Y.structureMap (show (sliceExtension
                  (degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op T⟩ from A).1.base.hom)

end HodgeAtoms.Stack
