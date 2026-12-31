module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_powers.algebra
import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_powers.psi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_cartier_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.invertible_tensor_dual_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR
open HodgeAtoms.Stack.IntegralSubstack
open CategoryTheory.MonoidalClosed
open CategoryTheory.MonoidalCategory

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

/-- The relative dualizing line exists. -/
theorem qrrFlowGRRDualizingLine_exists (F : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(F))
    (stable : β ≠ 0 ∨ 3 ≤ n) (σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i) :
    Nonempty (QrrFlowGRRDualizingLine F n β stable σ) := by
  obtain ⟨_, hflat, hpure⟩ :=
    actualStabilizationStableRange_morphism_properties F n β stable
  obtain ⟨hprop, hreg, -, -⟩ := forgettingSectionDivisors F n β stable σ
    (stableMapDMRealization_dm F n β) (stableMapDMRealization_dm F (n + 1) β)
  have hex : ∀ i : Fin n, ∃ D : StackEffectiveCartierDivisor M(F,n+1,β).X (hM(F,n+1,β)).1,
      ∀ (T : Scheme.{0}) (x : M(F,n+1,β).X.toSchPseudofunctor.obj ⟨op T⟩),
        letI := StackEffectiveCartierDivisor.isInvertible_lineBundle (hM(F,n+1,β)).1 D
        (locallyFreeSectionZeroSubstack (hM(F,n+1,β)).1
            (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1 D)
            ⟨inferInstance, inferInstance⟩
            (StackEffectiveCartierDivisor.canonicalSection (hM(F,n+1,β)).1 D)).objects.prop
              ⟨op T⟩ x ↔
          ∃ y : (StackOver.toOver M(F,n,β)).left.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty (((σ i).hom.left.app ⟨op T⟩).toFunctor.obj y ≅ x) := by
    intro i
    obtain ⟨D, hD, -⟩ := forgetting_marked_cartier_twist F n β stable i (σ i)
      (stableMapDMRealization_dm F n β) (stableMapDMRealization_dm F (n + 1) β)
      hflat hpure (hprop i) (hreg i)
    exact ⟨D, hD⟩
  choose D hD using hex
  let R' := structureSheafCommRing M(F,n+1,β).X.toSchPseudofunctor
  let cot : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf R') :=
    stackSectionCotangentModule (hM(F,n+1,β)).1
      (chosenStableMapMarkedCotangentPresentation F (n+1) β (hM(F,n+1,β)).1).hU
      (chosenStableMapMarkedCotangentPresentation F (n+1) β (hM(F,n+1,β)).1).π
      ((chosenStableMapMarkedCotangentPresentation F (n+1) β (hM(F,n+1,β)).1).σ 0)
  let aux : ℕ → SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf R') :=
    fun m => Nat.rec
      (motive := fun _ : ℕ => SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf R'))
      cot
      (fun m ih => if h : m < n then
        TauCeti.SheafOfModules.tensorProduct R' ih
          (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1
            (D ⟨n - 1 - m, by omega⟩)).dual
        else cot)
      m
  have haux0 : aux 0 = cot := rfl
  have hauxs : ∀ (m : ℕ) (h : m < n), aux (m + 1) =
      TauCeti.SheafOfModules.tensorProduct R' (aux m)
        (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1
          (D ⟨n - 1 - m, by omega⟩)).dual := by
    intro m h
    have hrfl : aux (m + 1) = if h' : m < n then
        TauCeti.SheafOfModules.tensorProduct R' (aux m)
          (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1
            (D ⟨n - 1 - m, by omega⟩)).dual
      else cot := rfl
    rw [hrfl, dif_pos h]
  have hcot : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf R') cot :=
    stableMapMarkedCotangentPresentation_spec F (n + 1) β (hM(F,n+1,β)).1 0
  have haux_inv : ∀ m : ℕ, TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf R') (aux m) := by
    intro m
    induction m with
    | zero => rw [haux0]; exact hcot
    | succ m ih =>
      change TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf R') (aux (m + 1))
      by_cases h : m < n
      · rw [hauxs m h]
        haveI : TauCeti.SheafOfModules.IsInvertible
            (R := TauCeti.SheafOfModules.ringCatSheaf R') (aux m) := ih
        haveI : TauCeti.SheafOfModules.IsInvertible
            (R := TauCeti.SheafOfModules.ringCatSheaf R')
            (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1
              (D ⟨n - 1 - m, by omega⟩)) :=
          StackEffectiveCartierDivisor.isInvertible_lineBundle (hM(F,n+1,β)).1
            (D ⟨n - 1 - m, by omega⟩)
        refine @TauCeti.SheafOfModules.IsInvertible.tensorProduct _ _ _ R' _ _ _ _ _ _
          (aux m)
          (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1
            (D ⟨n - 1 - m, by omega⟩)).dual ih ?_
        exact inferInstance
      · have hcape : aux (m + 1) = cot := by
          have hrfl : aux (m + 1) = if h' : m < n then
              TauCeti.SheafOfModules.tensorProduct R' (aux m)
                (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1
                  (D ⟨n - 1 - m, by omega⟩)).dual
            else cot := rfl
          rw [hrfl, dif_neg h]
        rw [hcape]; exact hcot
  let line : Fin (n + 1) → SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf R') :=
    fun k => aux (n - k.val)
  refine ⟨⟨D, hD, line, ?_, ?_, ?_⟩⟩
  · intro i
    show TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf M(F,n+1,β).X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison M(F,n+1,β).X).inv).obj (aux (n - i.val)))
    exact @isInvertible_restrictScalars_of_isIso _ _ _ _ _ _ _
      (structureSheafComparison M(F,n+1,β).X).inv _ (aux (n - i.val))
      (haux_inv (n - i.val))
  · intro i
    show Nonempty (aux (n - (i.val + 1)) ≅ TauCeti.SheafOfModules.tensorProduct R'
      (aux (n - i.val))
      (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1 (D i)))
    have hi : i.val < n := i.isLt
    have hcast : aux (n - i.val) = TauCeti.SheafOfModules.tensorProduct R'
        (aux (n - (i.val + 1)))
        (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1 (D i)).dual := by
      have hm : n - i.val = (n - (i.val + 1)) + 1 := by omega
      rw [hm, hauxs (n - (i.val + 1)) (by omega)]
      have hidx : D ⟨n - 1 - (n - (i.val + 1)), by omega⟩ = D i :=
        congrArg D (Fin.ext (by
          show n - 1 - (n - (i.val + 1)) = i.val
          omega))
      rw [hidx]
    rw [hcast]
    set P := StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1 (D i) with hPdef
    set N : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf R') :=
      aux (n - (i.val + 1)) with hNdef
    have hPinv : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf R') P :=
      StackEffectiveCartierDivisor.isInvertible_lineBundle (hM(F,n+1,β)).1 (D i)
    have hIso : IsIso ((ihom.ev P).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R'))) :=
      @SheafOfModules.isIso_evaluation_dual_of_isInvertible _ _ _ _ _ _ _ _ _ R' P hPinv
    let eP : P ⊗ P.dual ≅ SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R') :=
      @asIso _ _ _ _ ((ihom.ev P).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R'))) hIso
    let bridge : ∀ A B : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf R'),
        TauCeti.SheafOfModules.tensorProduct R' A B ≅ A ⊗ B :=
      fun A B => TauCeti.SheafOfModules.tensorProductIso R' A B ≪≫
        (SheafOfModules.tensorUnderlyingIso A B).symm
    exact ⟨(α_ N P.dual P ≪≫ whiskerLeftIso N (β_ P.dual P ≪≫ eP) ≪≫ ρ_ N).symm ≪≫
      whiskerRightIso (bridge N P.dual).symm P ≪≫
      (bridge (TauCeti.SheafOfModules.tensorProduct R' N P.dual) P).symm⟩
  · show Nonempty (aux (n - (Fin.last n).val) ≅
      stackSectionCotangentModule (hM(F,n+1,β)).1
        (chosenStableMapMarkedCotangentPresentation F (n+1) β (hM(F,n+1,β)).1).hU
        (chosenStableMapMarkedCotangentPresentation F (n+1) β (hM(F,n+1,β)).1).π
        ((chosenStableMapMarkedCotangentPresentation F (n+1) β (hM(F,n+1,β)).1).σ 0))
    rw [show n - (Fin.last n).val = 0 from Nat.sub_self n, haux0]
    exact ⟨Iso.refl _⟩

/-- On classes pulled back from the old stable maps, the powers of the cotangent class at the extra
marking, corrected along the sections, are the powers of the dualizing class. -/
theorem qrrFlowGRRDualizingLine_power {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n} {σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i}
    (Λ : QrrFlowGRRDualizingLine F n β stable σ)
    (flat : IsFlatMorphismDMStacks fg(F,n,β,stable).left)
    (pure : IsPureRelativeDimensionDMStacks fg(F,n,β,stable).left 1)
    (hs : ∀ i, IsProperMorphismDMStacks hM(F,n,β) hM(F,n+1,β) (σ i).hom)
    (j : ℕ) (x : CH[M(F,n,β)]) :
    stableMapPsiPowerTotal F (n+1) β 0 j
        (qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure x) -
      (if 1 ≤ j then ∑ i, qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i)
        (stableMapPsiPowerTotal F n β i (j-1) x) else 0) =
      (Λ.operator ^ j)
        (qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure x) := by
  obtain ⟨D, sum, commK, commQ, divisor⟩ := Λ.exists_divisor_operators σ flat pure hs
  rw [stableMapPsiPowerTotal_eq_pow F (n+1) β 0 j]
  have hq := fun i : Fin n => stableMapPsiPowerTotal_eq_pow F n β i (j-1)
  simp only [hq]
  exact qrrFlowGRRDualizingLine_power_algebra (stableMapPsiPowerTotal F (n+1) β 0 1) Λ.operator D
    (fun i => stableMapPsiPowerTotal F (n+1) β i.succ 1)
    (qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure)
    (fun i => qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i))
    (fun i => stableMapPsiPowerTotal F n β i 1) sum commK (fun i k => commQ i k.succ) divisor
    (stableMapPsiPowerTotal_pull σ flat pure hs)
    (fun i w => (stableMapPsiPowerTotal_push σ flat pure hs i w).1)
    (fun i k w => (stableMapPsiPowerTotal_push σ flat pure hs i w).2.2 k)
    (fun i w => (stableMapPsiPowerTotal_push σ flat pure hs i w).2.1) j x

end HodgeAtoms
