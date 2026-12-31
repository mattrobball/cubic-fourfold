module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.point_cast
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.coherent_slice_comparison

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom.api
public noncomputable section

open TauCeti.Stack
open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transport on the tautological curve supplies the target cell of a relabeling. -/
theorem stableMapRelabelingDataOfPointTransport
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n))
    {B C : StackInGroupoids.{0}}
    (b : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (iB : StackOver.Hom (⟨B, b⟩ : StackOver (Spec (.of ℂ))) ⟨B, b⟩)
    (j : StackOver.Hom (⟨C, h⟩ : StackOver (Spec (.of ℂ))) ⟨C, h⟩)
    (hiB : iB.left.IsFiberwiseEquiv) (hj : j.left.IsFiberwiseEquiv)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F)
    (hSliceU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (he : ∀ W : Scheme.{0}, (eAbs.app ⟨op W⟩).toFunctor.IsEquivalence)
    (transport :
    let iC : StackInGroupoids.Hom C C := j.left
    ∃ (e : Cell((stableMapDMRealization Y n β).X, B;
      (stableMapRelabelingMorphism Y n β σ).left ≫ p, p ≫ iB.left))
    (eC : Cell(C, B; iC ≫ q, q ≫ iB.left)),
    let r : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
        (stableMapDMRealization Y n β).X.toSchPseudofunctor :=
      (stableMapRelabelingMorphism Y n β σ).left
    let c : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor := iC
    let a : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := iB.left
    let π := twoFiberProduct.fst p q
    let ρ := twoFiberProduct.snd p q
    let w := twoFibreProductComm p q
    let L := (α_ π r p) ≪≫ whiskerLeftIso π e ≪≫ (α_ π p a).symm ≪≫ whiskerRightIso w a
    let R := (α_ ρ c q) ≪≫ whiskerLeftIso ρ eC ≪≫ (α_ ρ q a).symm
    let u := twoFiberProduct.lift p q (π ≫ r) (ρ ≫ c) (L ≪≫ R.symm)
    ∀ (W : Scheme.{0}) (k : W ⟶ Spec (.of ℂ)),
      let t := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
      let E : (tautologicalCurve Y n β).1.obj t →
          (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op W⟩ :=
        fun x => (eAbs.app ⟨op W⟩).toFunctor.obj ((iU.app t).toFunctor.obj x)
      let V := ((universalTargetMorphism Y n β).app t).toFunctor
      ∀ x, ∃ y, Nonempty ((u.app ⟨op W⟩).toFunctor.obj (E x) ≅ E y) ∧
        universalTargetCodomainPoint Y (V.obj y) = universalTargetCodomainPoint Y (V.obj x)) :
    Nonempty (StableMapRelabelingData Y n β σ b h p q F (twoFibreProductComm p q)) := by
  refine transport.elim fun E hE => hE.elim fun J hJ => ?_
  refine stableMapRelabelingDataOfTargetIso Y n β σ b h p q F iB j.left hiB hj
    (eqToIso (Over.w j)) E J ?_
  exact relabelTargetIsoOfSlicePoints Y n β p q iU eAbs F hF hSliceU he _ hJ

end HodgeAtoms.Stack
