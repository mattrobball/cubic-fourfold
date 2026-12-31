module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_line
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_line

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- The first Chern class of the dualizing line is that of its underlying line bundle. -/
theorem QrrFlowGRRDualizingLine.operator_eq {F : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n} {σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i}
    (Λ : QrrFlowGRRDualizingLine F n β stable σ) :
    Λ.operator = qrrFlowGRRLineTotal hM(F,n+1,β) ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison M(F,n+1,β).X).inv).obj (Λ.line 0)) (Λ.invertible 0) := by
  rfl

end HodgeAtoms
