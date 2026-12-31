module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.SchemeModulePullbackDerivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.right_kan_extension_precomp_fully_faithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.QuasiCoherentPullback
public import StacksFrontier.Homology.DerivedCategory.ModelComparisonTransport
import TauCeti.Topology.Sheaves.Cohomology.Instances
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleLocalSpace
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorComparison

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open CategoryTheory.Functor (whiskerLeft whiskerRight)
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry.Spaces
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard

local instance nativeCochainPullbackHasLeftDerivedFunctor {X S : Scheme.{u}} (f : X ⟶ S) :
    ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
  (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

set_option backward.isDefEq.respectTransparency false in
/-- The native cochain total left derived pullback is the homotopy total left derived
pullback at the standard model. The comparison is the identity on degreewise pullback
after `quotient ⋙ Qh ≅ Q`. -/
private noncomputable def nativeDerivedPullbackHomotopyIso {X S : Scheme.{u}} (f : X ⟶ S) :
    L[f] ≅
      @derivedPullback X.toRingedSpace S.toRingedSpace f.toLRSHom.toShHom
        (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) inferInstance := by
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
  let F := P.mapHomologicalComplex c ⋙ DerivedCategory.Q (C := Xm)
  haveI : F.HasLeftDerivedFunctor W :=
    Functor.HasLeftDerivedFunctor.mk' (LF := LF) (α := αQ ≫ δ)
      (L := DerivedCategory.Q (C := Ym))
  let α := F.totalLeftDerivedCounit (DerivedCategory.Q (C := Ym)) W
  let L0 := F.totalLeftDerived (DerivedCategory.Q (C := Ym)) W
  have hL : L[f] = L0 := rfl
  exact hL.symm ▸ (Functor.leftDerivedUnique L0 LF (αQ ≫ δ) α W).symm

attribute [local instance]
  Stacks.SheafOfModules.wEqualsLocallyBijective_opens

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from the Stacks derived pullback to the native total left
derived pullback, with its counit triangle on complexes: postcomposing with the
native counit gives the Stacks comparison to the degreewise pullback complex. -/
@[blueprint "native_derived_pullback_counit"]
theorem exists_derivedPullback_counit {X S : Scheme.{u}} (f : X ⟶ S) :
    ∃ c : L[f] ≅ @derivedPullback X.toRingedSpace S.toRingedSpace
          f.toLRSHom.toShHom
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
          inferInstance,
      ∀ T : CochainComplex S.Modules ℤ,
        c.inv.app (DerivedCategory.Q.obj T) ≫
            (@Functor.totalLeftDerivedCounit _ _ _ _ _ _
              ((Scheme.Modules.pullback f).mapHomologicalComplex
                  (ComplexShape.up ℤ) ⋙
                DerivedCategory.Q (C := X.Modules))
              DerivedCategory.Q
              (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))
              DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp
              (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose).app T =
          (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackNatTrans
            f.toLRSHom.toShHom).app T := by
  refine ⟨nativeDerivedPullbackHomotopyIso f, fun T => ?_⟩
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
  let F := P.mapHomologicalComplex c ⋙ DerivedCategory.Q (C := Xm)
  haveI : F.HasLeftDerivedFunctor W :=
    Functor.HasLeftDerivedFunctor.mk' (LF := LF) (α := αQ ≫ δ)
      (L := DerivedCategory.Q (C := Ym))
  let α := F.totalLeftDerivedCounit (DerivedCategory.Q (C := Ym)) W
  let L0 := F.totalLeftDerived (DerivedCategory.Q (C := Ym)) W
  have hL : L[f] = L0 := rfl
  have h1 : (Functor.leftDerivedNatTrans LF L0 (αQ ≫ δ) α W (𝟙 _)).app
        (DerivedCategory.Q.obj T) ≫ α.app T = (αQ ≫ δ).app T := by
    rw [Functor.leftDerivedNatTrans_app]
    simp
  have h2 : (αQ ≫ δ).app T =
      (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackNatTrans
        f.toLRSHom.toShHom).app T := by
    simp [Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackNatTrans, αQ, δ,
      α', LF, H, QhA, W_h, c, q, eQ, P, α_h, φ, Ym, Xm,
      Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback,
      Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison,
      Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules] <;> rfl
  exact h1.trans h2

/-- Native cochain derived pullback, at the standard model, agrees with
`Stacks.Duality.derivedPullback` at the locally small model, up to the comparison
of the two models. -/
@[blueprint "native_derived_pullback_iso_stacks"]
noncomputable def nativeDerivedPullbackIsoStacks {X S : Scheme.{u}} (f : X ⟶ S) :
    L[f] ⋙ (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor ≅
      (Stacks.StacksDraft.DerivedModel.schemeModulesComparison S).functor ⋙
        Stacks.Duality.derivedPullback f :=
  Functor.isoWhiskerRight (nativeDerivedPullbackHomotopyIso f)
      (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor ≪≫
    Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom

local notation "J[" X "]" => nativeZariskiDerivedLift X ⋙
  ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)

/-- The native étale comparison, transported across the identification of native
cochain derived pullback with `Stacks.Duality.derivedPullback`. The zariski mate
inside `nativeEtaleDerivedPullbackComparison` is not inverted. -/
@[blueprint "stacks_native_etale_derived_pullback"]
noncomputable def stacksNativeEtaleDerivedPullbackComparison {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    J[S] ⋙ ringedToposTotalLeftPullback _ _ φ ⟶
      (Stacks.StacksDraft.DerivedModel.schemeModulesComparison S).functor ⋙
        Stacks.Duality.derivedPullback f ⋙
        (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).inverse ⋙
        J[X] := by
  intro hX hS φ
  let E := Stacks.StacksDraft.DerivedModel.schemeModulesComparison
  let θ := nativeDerivedPullbackIsoStacks f
  let step1 : (L[f]) ≅ ((L[f]) ⋙ (E X).functor) ⋙ (E X).inverse :=
    (Functor.rightUnitor (L[f])).symm ≪≫
      Functor.isoWhiskerLeft (L[f]) (E X).unitIso ≪≫
      (Functor.associator (L[f]) (E X).functor (E X).inverse).symm
  let step2 : (L[f]) ⋙ J[X] ≅ (((L[f]) ⋙ (E X).functor) ⋙ (E X).inverse) ⋙ J[X] :=
    Functor.isoWhiskerRight step1 J[X]
  let step3 : (((L[f]) ⋙ (E X).functor) ⋙ (E X).inverse) ⋙ J[X] ≅
      (((E S).functor ⋙ Stacks.Duality.derivedPullback f) ⋙ (E X).inverse) ⋙ J[X] :=
    Functor.isoWhiskerRight (Functor.isoWhiskerRight θ (E X).inverse) J[X]
  let step4 :
      (((E S).functor ⋙ Stacks.Duality.derivedPullback f) ⋙ (E X).inverse) ⋙ J[X] ≅
        (E S).functor ⋙ Stacks.Duality.derivedPullback f ⋙ (E X).inverse ⋙ J[X] :=
    (Functor.associator ((E S).functor ⋙ Stacks.Duality.derivedPullback f)
        (E X).inverse J[X]) ≪≫
      (Functor.associator (E S).functor (Stacks.Duality.derivedPullback f)
        ((E X).inverse ⋙ J[X]))
  exact nativeEtaleDerivedPullbackComparison f ≫ (step2 ≪≫ step3 ≪≫ step4).hom

end HodgeAtoms.SchemeEtaleZariski
