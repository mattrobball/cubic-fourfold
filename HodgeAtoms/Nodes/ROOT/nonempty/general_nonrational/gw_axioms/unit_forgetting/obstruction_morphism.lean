module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.compatibility_given_geometry
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Sigma.Interval
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.ModelTheory.Bundled
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import Std.Sat.CNF.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- For the stable-range pair with n target markings and n + 1 source markings, the
first-marking contraction compares the actual stable-map obstruction morphisms over the
intermediate universal prestable curve. The induced theory on that base is compatible with
the n-marked theory by flat pullback and with the (n + 1)-marked theory by étale change of base. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism"]
theorem stableMapForgettingObstructionMorphism
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let S := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let abs := (Over.forget S).op.toPseudofunctor
    let M₀' := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let C₀ := (universalPrestableCurve.{0} n).over S
    let B₀' := prestableCurveStack (n + 1) S
    let stabilization := (actualStabilizationStableRange Y n β hStable).2.val
    let g : StackOver.Hom M' M := stabilization.2.1
    have compAssoc
        (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
        (G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1})
        (H : Cat.{0, 1} ⥤ᵖ Cat.{1, 1}) :
        (F.comp G).comp H = F.comp (G.comp H) := by
      simp only [Pseudofunctor.comp, Pseudofunctor.mk.injEq]
      constructor
      · rfl
      · constructor <;> apply heq_of_eq <;> funext <;> apply Iso.ext <;>
          simp [PrelaxFunctor.map₂Iso] <;> rfl
    stableMapUniversalSquareWith Y n β none (some (fun {B C} p π _ iU absU =>
      stableMapUniversalSquareWith Y (n + 1) β (some (fun {B' C'} p' π' =>
        ∃ (old : @StableMapRelativePOTData Y.scheme (Spec (.of ℂ)) Y.structureMap _ ((n : ℤ) - 3)
              M B C (twoFibreProductStack p π) p π
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p π) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p π)
              (twoFibreProductComm.{0, 1} p π)
              (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p π h F))
          (new : @StableMapRelativePOTData Y.scheme (Spec (.of ℂ)) Y.structureMap _
              (((n + 1 : ℕ) : ℤ) - 3) M' B' C' (twoFibreProductStack p' π') p' π'
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' π') (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' π')
              (twoFibreProductComm.{0, 1} p' π')
              (fun h F => IsUniversalStableMapTargetAbsoluteLift Y (n + 1) β p' π' h F))
          (hC : SmoothAlgebraicStackOfDimension
              (⟨C, old.h⟩ : StackOver (Spec (.of ℂ))) ((n : ℤ) + 1 - 3))
          (d : StackOver.Hom M' ⟨C, old.h⟩)
          (i : StackOver.Hom (⟨C, old.h⟩ : StackOver (Spec (.of ℂ))) ⟨B', new.b⟩)
          (e : (g.left ≫ p : M'.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ d.left ≫ π)
          (e' : ((𝟙 M'.X : StackInGroupoids.Hom M'.X M'.X) ≫ p' :
            M'.X.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ d.left ≫ i.left)
          (square : TwoCartesianSquare p π)
          (E : RelativePerfectObstructionTheory d.left new.hM hC.1)
          (hCurve : C.toSchPseudofunctor = sliceExtension C₀)
          (hNew : B'.toSchPseudofunctor = sliceExtension B₀'),
          let iModel : sliceExtension C₀ ⟶ sliceExtension B₀' :=
            eqToHom hCurve.symm ≫ i.left ≫ eqToHom hNew
          -- Compare the whole square cone, including e, with the selected slice stabilization.
          (∃ (inc : M₀' ⟶ abs.comp (sliceExtension M₀'))
            (k : M'.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct p π)
            (leftLeg : k ≫ TauCeti.Stack.twoFiberProduct.fst p π ≅ g.left)
            (rightLeg : k ≫ TauCeti.Stack.twoFiberProduct.snd p π ≅ d.left),
            IsSliceInclusion.{1, 0, 0, 1} M₀' inc ∧
            leftLeg.hom ▷ p ≫ e.hom =
              (α_ k (TauCeti.Stack.twoFiberProduct.fst p π) p).hom ≫
                k ◁ (twoFibreProductComm p π).hom ≫
                (α_ k (TauCeti.Stack.twoFiberProduct.snd p π) π).inv ≫ rightLeg.hom ▷ π ∧
            let left := liftStrongTrans.{1}
              (inc ≫ abs.whiskerLeft
                (eqToHom (degreeForgetfulMorphism_realization Y (n + 1) β).symm ≫ k))
            let right := stabilization.2.2.1 ≫ iU ≫ abs.whiskerLeft absU
            let reassoc := eqToHom (compAssoc abs (TauCeti.Stack.twoFiberProduct p π) catULift.{1})
            Nonempty (left ≫ reassoc ≅ right)) ∧
          -- The same étale leg used in e' is prestabilization on the entire slice.
          (∃ (iSlice : C₀ ⟶ B₀')
            (a : Pseudofunctor.CoGrothendieck.map iModel ⋙ sliceExtensionTotalComparison B₀' ≅
              sliceExtensionTotalComparison C₀ ⋙ Pseudofunctor.CoGrothendieck.map iSlice),
            (∀ x, (Pseudofunctor.CoGrothendieck.forget B₀').IsHomLift
              (𝟙 ((sliceExtensionTotalComparison C₀).obj x).base) (a.hom.app x)) ∧
            IsPrestableExtraMarkMorphism iSlice) ∧
          square.apex = M'.X.toSchPseudofunctor ∧
          HEq square.fst g.left ∧ HEq square.snd d.left ∧ HEq square.comm e ∧
          IsRepresentableWith (HoldsViaSome @Etale) i.left ∧
          old.pot.IsBaseChangeCompatible E g.left π e ∧
          new.pot.IsBaseChangeCompatible E (𝟙 M'.X) i.left e')))) := by
  exact stableMapForgettingObstructionMorphismOfGeometry Y n β hStable
    (stableMapForgettingGeometry Y n β hStable)

end HodgeAtoms.Stack
