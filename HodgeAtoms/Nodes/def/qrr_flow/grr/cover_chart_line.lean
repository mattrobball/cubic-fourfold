module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_lines
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_classified_line
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_marked_model
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_prestable
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
/-! # The dualizing bundle of the ambient curve of a scheme cover -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)
local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

attribute [local instance] CategoryTheory.uliftCategory

theorem qrrCover_chartLine {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n} {σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i}
    (Λ : QrrFlowGRRDualizingLine F n β stable σ) (i : Fin n)
    (T : Over B₀) [LocallyOfFiniteType T.hom] (f : StackOver.Hom h(T) M(F,n,β))
    (E : StackFiniteLocallyFreeModule M(F,n+1,β).X)
    (hr : ∀ x t, (E.pullback x).rank t = 1)
    (eE : stackFiniteLocallyFree_toEtale E ≅
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison M(F,n+1,β).X).inv).obj (Λ.line 0)) :
    ∃ (P : PointedPrestableFamily T.left n)
      (a : StackInGroupoids.Hom (schemeStack P.total) M(F,n+1,β).X),
      IsTwoCartesian a (schemeStackMap P.toBase)
        (actualStabilizationStableRange F n β stable).2.val.2.1.left f.left ∧
      Nonempty ((E.pullback (schemePointObject a)).obj ≅
        @schemeNodalDualizingLine T.left T.left P.total (𝟙 T.left) P.toBase P.toBase
          (Category.comp_id _) P.prestableFamily) := by
  have := degreeStableMapProperty_isClosed F (n+1) β
  refine (qrrCover_markedModel F n β stable T f).elim fun A h => ?_
  refine h.elim fun π h => h.elim fun L h => h.elim fun η H => ?_
  refine ⟨A.curve, L.left, ?_, ?_⟩
  · have cart := H.2.2.1
    rw [H.2.1] at cart
    exact isTwoCartesian_swap cart
  refine H.2.2.2.2.2.2.elim fun e h => h.elim fun r h => h.elim fun hb h => h.elim fun hs h => ?_
  exact qrrCover_classifiedLine Λ i T E hr eE A L η H.1 H.2.2.2.2.1
    (fun j => H.2.2.2.2.2.1 j (σ j)) e r hb hs h.1 h.2

end HodgeAtoms
