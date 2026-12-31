module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.RelativeDescentStandardModel
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.QuasiCoherentPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.right_kan_extension_precomp_fully_faithful

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Functor (whiskerLeft whiskerRight)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "B[" f "]" =>
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    (AlgebraicGeometry.LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
local notation "β[" f "]" =>
  Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison
    (AlgebraicGeometry.LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
/-- The standard ringed-space derived pullback is a left derived functor of degreewise pullback
when its comparison is read on cochain complexes through the derived-category quotient. -/
@[blueprint "scheme_ringed_pullback_cochain_left_derived"]
theorem nativeDerivedPullbackIsLeftDerived {X S : Scheme.{u}} (f : X ⟶ S) :
    (B[f]).IsLeftDerivedFunctor
      (L := DerivedCategory.Q (C :=
        SheafOfModules.{u} (Stacks.structureSheafRing S.toRingedSpace)))
      (F := (Stacks.RingedSpaceModuleAdjunction.modulePullback
        (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C :=
          SheafOfModules.{u} (Stacks.structureSheafRing X.toRingedSpace)))
      β[f]
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (Stacks.structureSheafRing S.toRingedSpace))
        (ComplexShape.up ℤ)) := by
  let c := ComplexShape.up ℤ
  let φ := f.toLRSHom.toShHom
  let P := Stacks.RingedSpaceModuleAdjunction.modulePullback φ
  let H := pullbackOnHomotopy φ
  let Ym := SheafOfModules.{u} (Stacks.structureSheafRing S.toRingedSpace)
  let Xm := SheafOfModules.{u} (Stacks.structureSheafRing X.toRingedSpace)
  let QhA := DerivedCategory.Qh (C := Ym)
  let q := HomotopyCategory.quotient Ym c
  let W := HomologicalComplex.quasiIso Ym c
  let W_h := HomotopyCategory.quasiIso Ym c
  haveI : H.HasLeftDerivedFunctor W_h :=
    hasLeftDerivedFunctor_pullbackOnHomotopy φ
  let LF := H.totalLeftDerived QhA W_h
  let α_h : QhA ⋙ LF ⟶ H := H.totalLeftDerivedCounit QhA W_h
  haveI : LF.IsLeftDerivedFunctor α_h W_h := inferInstance
  haveI : LF.IsRightKanExtension α_h :=
    (H.totalLeftDerived QhA W_h).isLeftDerivedFunctor_iff_isRightKanExtension α_h W_h |>.mp
      inferInstance
  have hh : ((Functor.whiskeringLeft _ _ (DerivedCategory X.Modules)).obj q).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  let α' : (q ⋙ QhA) ⋙ LF ⟶ q ⋙ H :=
    (Functor.associator q QhA LF).hom ≫ whiskerLeft q α_h
  haveI : LF.IsRightKanExtension α' :=
    HodgeAtoms.isRightKanExtension_precomp_of_fullyFaithful α_h q hh
  let eQ := DerivedCategory.quotientCompQhIso Ym
  let αQ : DerivedCategory.Q (C := Ym) ⋙ LF ⟶ q ⋙ H :=
    whiskerRight eQ.inv LF ≫ α'
  haveI : LF.IsRightKanExtension αQ := by
    constructor
    let e := Functor.rightExtensionEquivalenceOfIso₁ eQ (q ⋙ H)
    have hp : PreservesLimitsOfSize.{0, 0} e.functor :=
      e.symm.toAdjunction.rightAdjoint_preservesLimits
    have hp' : PreservesLimitsOfShape (Discrete PEmpty.{1}) e.functor :=
      hp.preservesLimitsOfShape
    have hp'' : PreservesLimit (Functor.empty _) e.functor := hp'.preservesLimit
    exact ⟨IsTerminal.isTerminalObj e.functor (Functor.RightExtension.mk LF α')
      (Functor.isUniversalOfIsRightKanExtension LF α')⟩
  let δ : q ⋙ H ⟶ P.mapHomologicalComplex c ⋙ DerivedCategory.Q (C := Xm) :=
    (Functor.associator q (P.mapHomotopyCategory c) DerivedCategory.Qh).inv ≫
      whiskerRight (P.mapHomotopyCategoryFactors c).hom DerivedCategory.Qh ≫
      (Functor.associator (P.mapHomologicalComplex c) (HomotopyCategory.quotient Xm c)
        DerivedCategory.Qh).hom ≫
      whiskerLeft (P.mapHomologicalComplex c) (DerivedCategory.quotientCompQhIso Xm).hom
  haveI : IsIso (Functor.associator q (P.mapHomotopyCategory c) DerivedCategory.Qh).inv :=
    inferInstance
  haveI : IsIso (whiskerRight (P.mapHomotopyCategoryFactors c).hom DerivedCategory.Qh) :=
    inferInstance
  haveI : IsIso ((Functor.associator (P.mapHomologicalComplex c) (HomotopyCategory.quotient Xm c)
      DerivedCategory.Qh).hom) := inferInstance
  haveI : IsIso (whiskerLeft (P.mapHomologicalComplex c)
      (DerivedCategory.quotientCompQhIso Xm).hom) := inferInstance
  haveI : IsIso δ := by
    dsimp only [δ]
    infer_instance
  haveI : LF.IsLeftDerivedFunctor (αQ ≫ δ) W := ⟨inferInstance⟩
  have hβ : αQ ≫ δ = β[f] := by
    ext K
    simp only [αQ, α', α_h, δ,
      Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison,
      Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison,
      NatTrans.comp_app, Category.assoc]
    rfl
  have h : LF.IsLeftDerivedFunctor (αQ ≫ δ) W := inferInstance
  change (B[f]).IsLeftDerivedFunctor β[f] W
  exact hβ ▸ h

end HodgeAtoms.SchemeEtaleZariski
