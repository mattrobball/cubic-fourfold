module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.hasStableMapForgettingGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.hasStableMapForgettingGeometry

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The predicate `hasStableMapForgettingGeometry` unfolds to its explicit package. -/
theorem hasStableMapForgettingGeometry_iff
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    hasStableMapForgettingGeometry Y n β hStable ↔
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
          IsRepresentableWith (HoldsViaSome @Etale) i.left)))) := by
  constructor <;> intro h <;> exact h

end HodgeAtoms.Stack
