module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.result
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

-- One form for these instances, the one that the public statement of `twoTermIndexComplex` uses.
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Stacks.CategoryTheory.Abelian.abelianRegular

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0
set_option quotPrecheck false in
local notation "step₀₁" => (show (ComplexShape.up ℤ).Rel 0 1 from by decide)


variable
    {CY CC CM CT CCT : Type 1}
    [SmallCategory.{1} CY] [SmallCategory.{1} CC] [SmallCategory.{1} CM]
    [SmallCategory.{1} CT] [SmallCategory.{1} CCT]
    {JY : GrothendieckTopology CY} {JC : GrothendieckTopology CC} {JM : GrothendieckTopology CM}
    {JT : GrothendieckTopology CT} {JCT : GrothendieckTopology CCT}
    (RY : Sheaf JY CommRingCat.{1}) (RC : Sheaf JC CommRingCat.{1})
    (RM : Sheaf JM CommRingCat.{1}) (RTr : Sheaf JT CommRingCat.{1})
    (RCT : Sheaf JCT CommRingCat.{1})
    (πEt : RingedToposMorphism RM RC) (fEt : RingedToposMorphism RY RC)
    (rEt : RingedToposMorphism RC RCT) (gEt : RingedToposMorphism RM RTr)
    (πTEt : RingedToposMorphism RTr RCT) (fTEt : RingedToposMorphism RY RCT)
    (S : ShortComplex (SheafOfModules.{1} (ringCatSheaf RY)))
    (iA : (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RM)) 0).obj
        ((moduleDirectImage πEt).obj ((modulePullback RY RC fEt).obj S.X₂)) ≅
      (unboundedTotalDirectImage πEt).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) 0).obj
          ((modulePullback RY RC fEt).obj S.X₂)))
    (iB : (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RM)) 0).obj
        ((moduleDirectImage πEt).obj ((modulePullback RY RC fEt).obj S.X₃)) ≅
      (unboundedTotalDirectImage πEt).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) 0).obj
          ((modulePullback RY RC fEt).obj S.X₃)))
    (iV : (unboundedTotalDirectImage πEt).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) 0).obj
          ((modulePullback RY RC fEt).obj S.X₁)) ≅
      DerivedCategory.Q.obj (HomologicalComplex.double
        ((moduleDirectImage πEt).map ((modulePullback RY RC fEt).map S.g)) step₀₁))
    (pullComp : modulePullback RY RCT fTEt ≅
      modulePullback RY RC fEt ⋙ modulePullback RC RCT rEt)
    (derivedBC : unboundedTotalDirectImage πEt ⋙ ringedToposTotalLeftPullback RM RTr gEt ⟶
      ringedToposTotalLeftPullback RC RCT rEt ⋙ unboundedTotalDirectImage πTEt)
    (ordinaryBC : moduleDirectImage πEt ⋙ modulePullback RM RTr gEt ⟶
      modulePullback RC RCT rEt ⋙ moduleDirectImage πTEt)

/-- `TwoTermBaseChangeResult` from the degree-zero compatibility of base change for the middle and
right terms, given as `RingedDegreeZeroCompat`. -/
theorem twoTermBaseChangeResult_of_compat
    (hPullV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RC)
      ((modulePullback RY RC fEt).obj S.X₁))
    (hPullA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RC)
      ((modulePullback RY RC fEt).obj S.X₂))
    (hPullB : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RC)
      ((modulePullback RY RC fEt).obj S.X₃))
    (hPA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RM)
      ((moduleDirectImage πEt).obj ((modulePullback RY RC fEt).obj S.X₂)))
    (hPB : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RM)
      ((moduleDirectImage πEt).obj ((modulePullback RY RC fEt).obj S.X₃)))
    [(modulePullback RY RC fEt).Additive]
    (hPullSES : (S.map (modulePullback RY RC fEt)).ShortExact)
    (hALf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RTr)
      ((moduleDirectImage πTEt).obj ((modulePullback RC RCT rEt).obj ((modulePullback RY RC fEt).obj S.X₂))))
    (hAOrd : IsIso (ordinaryBC.app ((modulePullback RY RC fEt).obj S.X₂)))
    (hADeg : ∀ n : ℤ, IsIso (derivedBC.app
      ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) n).obj
        ((modulePullback RY RC fEt).obj S.X₂))))
    (hACompat : RingedDegreeZeroCompat RC RM RTr RCT πEt rEt gEt πTEt derivedBC ordinaryBC
      ((modulePullback RY RC fEt).obj S.X₂) iA)
    (hBLf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RTr)
      ((moduleDirectImage πTEt).obj ((modulePullback RC RCT rEt).obj ((modulePullback RY RC fEt).obj S.X₃))))
    (hBOrd : IsIso (ordinaryBC.app ((modulePullback RY RC fEt).obj S.X₃)))
    (hBDeg : ∀ n : ℤ, IsIso (derivedBC.app
      ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) n).obj
        ((modulePullback RY RC fEt).obj S.X₃))))
    (hBCompat : RingedDegreeZeroCompat RC RM RTr RCT πEt rEt gEt πTEt derivedBC ordinaryBC
      ((modulePullback RY RC fEt).obj S.X₃) iB)
    :
    TwoTermBaseChangeResult RY RC RM RTr RCT πEt fEt rEt gEt πTEt fTEt S iA iB iV pullComp
      derivedBC ordinaryBC := by
  obtain ⟨iAT0, hA⟩ := hACompat.exists_iso
  obtain ⟨iBT0, hB⟩ := hBCompat.exists_iso
  exact twoTermBaseChangeResult_of_step RY RC RM RTr RCT πEt fEt rEt gEt πTEt fTEt S iA iB iV pullComp
    derivedBC ordinaryBC hPullV hPullA hPullB hPA hPB hPullSES hALf hAOrd hADeg iAT0 hA.eq
    hBLf hBOrd hBDeg iBT0 hB.eq

end HodgeAtoms.Stack
