module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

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

/-- The relative dualizing line of the map forgetting the extra marking: the line which gives the
cotangent line at the extra marking after twisting by the divisors of all the sections, one after
the other. -/
structure QrrFlowGRRDualizingLine (F : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(F))
    (stable : β ≠ 0 ∨ 3 ≤ n) (σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i) where
  /-- The divisors of the sections. -/
  divisor : Fin n → StackEffectiveCartierDivisor M(F,n+1,β).X (hM(F,n+1,β)).1
  divisor_iff : ∀ (i : Fin n) (T : Scheme.{0}) (x : M(F,n+1,β).X.toSchPseudofunctor.obj ⟨op T⟩),
    letI := StackEffectiveCartierDivisor.isInvertible_lineBundle (hM(F,n+1,β)).1 (divisor i)
    (locallyFreeSectionZeroSubstack (hM(F,n+1,β)).1
        (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1 (divisor i))
        ⟨inferInstance, inferInstance⟩
        (StackEffectiveCartierDivisor.canonicalSection (hM(F,n+1,β)).1 (divisor i))).objects.prop
          ⟨op T⟩ x ↔
      ∃ y : (StackOver.toOver M(F,n,β)).left.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((σ i).hom.left.app ⟨op T⟩).toFunctor.obj y ≅ x)
  /-- The dualizing line twisted by the first divisors. -/
  line : Fin (n+1) → SheafOfModules.{1}
    (ringCatSheaf (structureSheafCommRing M(F,n+1,β).X.toSchPseudofunctor))
  invertible : ∀ i, TauCeti.SheafOfModules.IsInvertible
    (R := structureSheaf M(F,n+1,β).X.toSchPseudofunctor)
    ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M(F,n+1,β).X).inv).obj (line i))
  step : ∀ i : Fin n, Nonempty (line i.succ ≅ TauCeti.SheafOfModules.tensorProduct
    (structureSheafCommRing M(F,n+1,β).X.toSchPseudofunctor) (line i.castSucc)
    (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1 (divisor i)))
  last : let p := chosenStableMapMarkedCotangentPresentation F (n+1) β (hM(F,n+1,β)).1
    Nonempty (line (Fin.last n) ≅ stackSectionCotangentModule (hM(F,n+1,β)).1 p.hU p.π (p.σ 0))

/-- The first Chern class of the relative dualizing line on all rational Chow groups. -/
def QrrFlowGRRDualizingLine.operator {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n} {σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i}
    (Λ : QrrFlowGRRDualizingLine F n β stable σ) : Module.End ℚ CH[M(F,n+1,β)] :=
  DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ (m - 1)).comp
    (@firstChernChowOperation ℂ _ M(F,n+1,β) hM(F,n+1,β)
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M(F,n+1,β).X).inv).obj
        (Λ.line 0)) (Λ.invertible 0) m)

end HodgeAtoms
