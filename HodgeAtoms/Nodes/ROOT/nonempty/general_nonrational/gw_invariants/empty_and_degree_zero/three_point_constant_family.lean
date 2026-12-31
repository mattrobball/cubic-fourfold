module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_three_point_constant_family_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_three_point_constant_family_equivalence
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.List

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- The constant maps on the fixed three-pointed line identify `Y` with `M_{0,3}(Y,0)`, compatibly
with evaluation and the small diagonal, in families over every complex scheme.
Decomposes into the family construction and the equivalence/evaluation step. -/
@[blueprint "degree_zero_three_point_constant_family"]
theorem degreeZero_threePoint_constantFamily (Y : SmoothProjectiveComplexVariety) :
    let S := Spec (CommRingCat.of ℂ)
    let YStack : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let M₃ := stableMapDMRealization Y 3 0
    let Yn₃ := schemePower Y.over 3
    let Yn₃Stack : StackOver S := ⟨schemeStack Yn₃.left, schemeStackMap Yn₃.hom⟩
    let ev₃ : StackOver.Hom M₃ Yn₃Stack := evaluationProductMorphism Y 3 0
    let diagonal := schemePowerLift Y.over 3 (fun _ => 𝟙 Y.over)
    let diagonalStack : StackOver.Hom YStack Yn₃Stack :=
      StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
        change _ ≫ diagonal.left ≫ Yn₃.hom = _ ≫ Y.over.hom
        rw [Over.w diagonal])
    let line := ProjectiveSpace.toBase (Fin 2) S
    -- In the coordinate X₁ / X₀ these vectors give 0, 1 and ∞.
    let coordinates : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![1, 1], ![0, 1]]
    let marks : Fin 3 → (S ⟶ ProjectiveSpace (Fin 2) S) := fun i =>
      ComplexProjectiveSpace.vectorToProjectiveSpace (n := 1) (coordinates i) (by
        intro h
        fin_cases i <;> first
        | simpa [coordinates] using congrFun h (0 : Fin 2)
        | simpa [coordinates] using congrFun h (1 : Fin 2))
    letI := degreeStableMapProperty_isClosed Y 3 0
    let threePointFamilies := (degreeStableMapProperty Y 3 0).fullsubcategory
    ∃ constant : StackOver.Hom YStack M₃,
      constant.left.IsFiberwiseEquiv ∧
      Nonempty (Cell(YStack.X, Yn₃Stack.X;
        constant.left.vcomp ev₃.left, diagonalStack.left)) ∧
      ∀ (T : Over S) (y : T ⟶ Y.over),
        let yPoint : YStack.X.toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨y.left⟩⟩
        let image := ((constant.left.app ⟨op T.left⟩).toFunctor.obj yPoint)
        ∃ ξ : threePointFamilies.obj ⟨op (Over.mk T.hom)⟩,
          (inclFibre (F := threePointFamilies) T.left T.hom).obj ξ = image ∧
          let family := ξ.obj.of.obj
          ∃ e : family.curve.total ≅ pullback line T.hom,
            e.hom ≫ pullback.snd line T.hom = family.curve.toBase ∧
            (∀ i, family.curve.marking i ≫ e.hom ≫ pullback.fst line T.hom = T.hom ≫ marks i) ∧
            family.map ≫ pullback.fst Y.structureMap T.hom =
              e.hom ≫ pullback.snd line T.hom ≫ y.left := by
  obtain ⟨constant, hFam⟩ := degreeZero_threePoint_constantFamily_family Y
  obtain ⟨hEq, hEv⟩ := degreeZero_threePoint_constantFamily_equivalence Y constant hFam
  exact ⟨constant, hEq, hEv, hFam⟩

end HodgeAtoms
