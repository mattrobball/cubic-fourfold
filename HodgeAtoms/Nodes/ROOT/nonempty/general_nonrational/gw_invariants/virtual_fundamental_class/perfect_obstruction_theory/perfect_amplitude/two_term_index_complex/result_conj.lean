module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.result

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
    (ordinaryBC ordinaryBC' : moduleDirectImage πEt ⋙ modulePullback RM RTr gEt ⟶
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
  (ordinaryBC'.app ((pull').obj E) ≫ (pushT').map (pullComp.inv.app E))
set_option quotPrecheck false in
local notation "D'" => HomologicalComplex.double ((push').map ((pull').map S.g)) step₀₁
set_option quotPrecheck false in
local notation "DT'" => HomologicalComplex.double ((pushT').map ((pullT').map S.g)) step₀₁

/-- The conclusions of `TwoTermBaseChangeResult` as one conjunction, with the ordinary base-change
map replaced by an equal one. The statement is over arbitrary ringed sites, so a concrete family
only has to match it once. -/
theorem TwoTermBaseChangeResult.conj_of_eq
    (R : TwoTermBaseChangeResult RY RC RM RTr RCT πEt fEt rEt gEt πTEt fTEt S iA iB iV pullComp
      derivedBC ordinaryBC)
    (h : ordinaryBC = ordinaryBC') :
      IsIso bc⟨S.X₁⟩ ∧
      IsIso bc⟨S.X₂⟩ ∧
      IsIso bc⟨S.X₃⟩ ∧
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf RTr)
    ((pushT').obj ((pullT').obj S.X₂)) ∧
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf RTr)
    ((pushT').obj ((pullT').obj S.X₃)) ∧
      IsIso bc₀⟨S.X₂⟩ ∧
      IsIso bc₀⟨S.X₃⟩ ∧
      IsIso ((ringedToposPullbackCochainComparison RM RTr gEt).app D') ∧
      (letI : (gstar').Additive := (modulePullback_preserves_kflat_and_quasi_iso RM RTr gEt).choose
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
          DerivedCategory.Q.map γ.hom) := by
  subst h
  exact ⟨R.isoV, R.isoA, R.isoB, R.finiteA, R.finiteB, R.ordinaryA, R.ordinaryB, R.compare, R.realize⟩

end HodgeAtoms.Stack
