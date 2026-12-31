module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.step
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

set_option quotPrecheck false in
local notation "pull'" => modulePullback RY RC fEt
set_option quotPrecheck false in
local notation "push'" => moduleDirectImage πEt
set_option quotPrecheck false in
local notation "pullT'" => modulePullback RY RCT fTEt
set_option quotPrecheck false in
local notation "pushT'" => moduleDirectImage πTEt
set_option quotPrecheck false in
local notation "gstar'" => modulePullback RM RTr gEt
set_option quotPrecheck false in
local notation "RT'" => unboundedTotalDirectImage πTEt
set_option quotPrecheck false in
local notation "Lg'" => ringedToposTotalLeftPullback RM RTr gEt
set_option quotPrecheck false in
local notation "sC'" => DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) 0
set_option quotPrecheck false in
local notation "sT'" => DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RTr)) 0
set_option quotPrecheck false in
local notation "sCT'" => DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RCT)) 0
set_option quotPrecheck false in
local notation "bc⟨" E "⟩" =>
  (derivedBC.app ((sC').obj ((pull').obj E)) ≫
    (RT').map (ringedToposSinglePullbackComparison rEt 0 ((pull').obj E) ≫
      (sCT').map (pullComp.inv.app E)))
set_option quotPrecheck false in
local notation "bc₀⟨" E "⟩" =>
  (ordinaryBC.app ((pull').obj E) ≫ (pushT').map (pullComp.inv.app E))
set_option quotPrecheck false in
local notation "D'" => HomologicalComplex.double ((push').map ((pull').map S.g)) step₀₁
set_option quotPrecheck false in
local notation "DT'" => HomologicalComplex.double ((pushT').map ((pullT').map S.g)) step₀₁

/-- The base-change conclusions for a two-term index complex, over arbitrary ringed sites: the
derived and ordinary comparisons are isomorphisms, the ordinary direct images are finite locally
free, and one isomorphism of two-term complexes realizes the derived comparison. -/
structure TwoTermBaseChangeResult : Prop where
  isoV : IsIso bc⟨S.X₁⟩
  isoA : IsIso bc⟨S.X₂⟩
  isoB : IsIso bc⟨S.X₃⟩
  finiteA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RTr)
    ((pushT').obj ((pullT').obj S.X₂))
  finiteB : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RTr)
    ((pushT').obj ((pullT').obj S.X₃))
  ordinaryA : IsIso bc₀⟨S.X₂⟩
  ordinaryB : IsIso bc₀⟨S.X₃⟩
  compare : IsIso ((ringedToposPullbackCochainComparison RM RTr gEt).app D')
  realize :
    letI : (gstar').Additive := (modulePullback_preserves_kflat_and_quasi_iso RM RTr gEt).choose
    ∃ (iAT : (sT').obj ((pushT').obj ((pullT').obj S.X₂)) ≅
          (RT').obj ((sCT').obj ((pullT').obj S.X₂)))
      (iBT : (sT').obj ((pushT').obj ((pullT').obj S.X₃)) ≅
          (RT').obj ((sCT').obj ((pullT').obj S.X₃)))
      (iVT : (RT').obj ((sCT').obj ((pullT').obj S.X₁)) ≅ DerivedCategory.Q.obj DT')
      (γ : ((gstar').mapHomologicalComplex (ComplexShape.up ℤ)).obj D' ≅ DT'),
      (Lg').map iA.hom ≫ bc⟨S.X₂⟩ =
        ringedToposSinglePullbackComparison gEt 0 ((push').obj ((pull').obj S.X₂)) ≫
          (sT').map bc₀⟨S.X₂⟩ ≫ iAT.hom ∧
      (Lg').map iB.hom ≫ bc⟨S.X₃⟩ =
        ringedToposSinglePullbackComparison gEt 0 ((push').obj ((pull').obj S.X₃)) ≫
          (sT').map bc₀⟨S.X₃⟩ ≫ iBT.hom ∧
      γ.hom.f 0 ≫ (HomologicalComplex.doubleXIso₀
          ((pushT').map ((pullT').map S.g)) step₀₁).hom =
        (gstar').map (HomologicalComplex.doubleXIso₀
          ((push').map ((pull').map S.g)) step₀₁).hom ≫ bc₀⟨S.X₂⟩ ∧
      γ.hom.f 1 ≫ (HomologicalComplex.doubleXIso₁
          ((pushT').map ((pullT').map S.g)) step₀₁ (by decide)).hom =
        (gstar').map (HomologicalComplex.doubleXIso₁
          ((push').map ((pull').map S.g)) step₀₁ (by decide)).hom ≫ bc₀⟨S.X₃⟩ ∧
      bc⟨S.X₁⟩ ≫ iVT.hom =
        (Lg').map iV.hom ≫ (ringedToposPullbackCochainComparison RM RTr gEt).app D' ≫
          DerivedCategory.Q.map γ.hom

/-- The base-change step gives all the conclusions of `TwoTermBaseChangeResult`. -/
theorem twoTermBaseChangeResult_of_step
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
      ((moduleDirectImage πTEt).obj
        ((modulePullback RC RCT rEt).obj ((modulePullback RY RC fEt).obj S.X₂))))
    (hAOrd : IsIso (ordinaryBC.app ((modulePullback RY RC fEt).obj S.X₂)))
    (hADeg : ∀ n : ℤ, IsIso (derivedBC.app
      ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) n).obj
        ((modulePullback RY RC fEt).obj S.X₂))))
    (iAT0 : (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RTr)) 0).obj
        ((moduleDirectImage πTEt).obj
          ((modulePullback RC RCT rEt).obj ((modulePullback RY RC fEt).obj S.X₂))) ≅
      (unboundedTotalDirectImage πTEt).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RCT)) 0).obj
          ((modulePullback RC RCT rEt).obj ((modulePullback RY RC fEt).obj S.X₂))))
    (hiAT0 : (ringedToposTotalLeftPullback RM RTr gEt).map iA.hom ≫
        derivedBC.app ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) 0).obj
          ((modulePullback RY RC fEt).obj S.X₂)) ≫
        (unboundedTotalDirectImage πTEt).map
          (ringedToposSinglePullbackComparison rEt 0 ((modulePullback RY RC fEt).obj S.X₂)) =
      ringedToposSinglePullbackComparison gEt 0
          ((moduleDirectImage πEt).obj ((modulePullback RY RC fEt).obj S.X₂)) ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RTr)) 0).map
          (ordinaryBC.app ((modulePullback RY RC fEt).obj S.X₂)) ≫ iAT0.hom)
    (hBLf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RTr)
      ((moduleDirectImage πTEt).obj
        ((modulePullback RC RCT rEt).obj ((modulePullback RY RC fEt).obj S.X₃))))
    (hBOrd : IsIso (ordinaryBC.app ((modulePullback RY RC fEt).obj S.X₃)))
    (hBDeg : ∀ n : ℤ, IsIso (derivedBC.app
      ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) n).obj
        ((modulePullback RY RC fEt).obj S.X₃))))
    (iBT0 : (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RTr)) 0).obj
        ((moduleDirectImage πTEt).obj
          ((modulePullback RC RCT rEt).obj ((modulePullback RY RC fEt).obj S.X₃))) ≅
      (unboundedTotalDirectImage πTEt).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RCT)) 0).obj
          ((modulePullback RC RCT rEt).obj ((modulePullback RY RC fEt).obj S.X₃))))
    (hiBT0 : (ringedToposTotalLeftPullback RM RTr gEt).map iB.hom ≫
        derivedBC.app ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RC)) 0).obj
          ((modulePullback RY RC fEt).obj S.X₃)) ≫
        (unboundedTotalDirectImage πTEt).map
          (ringedToposSinglePullbackComparison rEt 0 ((modulePullback RY RC fEt).obj S.X₃)) =
      ringedToposSinglePullbackComparison gEt 0
          ((moduleDirectImage πEt).obj ((modulePullback RY RC fEt).obj S.X₃)) ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf RTr)) 0).map
          (ordinaryBC.app ((modulePullback RY RC fEt).obj S.X₃)) ≫ iBT0.hom) :
    TwoTermBaseChangeResult RY RC RM RTr RCT πEt fEt rEt gEt πTEt fTEt S iA iB iV
      pullComp derivedBC ordinaryBC := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    twoTermIndexComplex_baseChangeStep RY RC RM RTr RCT πEt fEt rEt gEt πTEt fTEt S
      hPullV hPullA hPullB hPA hPB hPullSES iA iB iV pullComp derivedBC ordinaryBC
      hALf hAOrd hADeg iAT0 hiAT0 hBLf hBOrd hBDeg iBT0 hiBT0
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end HodgeAtoms.Stack
