module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedPullbackToSheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback derivedAdjunction)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open Opposite TopologicalSpace
open CategoryTheory.Limits (IsTerminal isTerminalTop)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- The comparison of the inverse image of abelian sheaves with the derived pullback of modules, as
a natural map on derived categories, with its value on a module placed in one degree. -/
theorem exists_derivedPullback_toSheaf_comparison {P P' : Scheme.{u}} (h : P' ⟶ P) :
    ∃ η : derivedToSheaf P ⋙ derivedInverseImage h ⟶ L[h] ⋙ derivedToSheaf P',
      ∀ (j : ℤ) (T : P.Modules) (T' : P'.Modules) (θ : (pullback h).obj T ≅ T'),
        η.app ((D[P, j]).obj T) ≫
            (derivedToSheaf P').map (isSchemeAffinePullSingle h j θ) ≫
            (derivedToSheafSingle P' j).hom.app T' =
          (derivedInverseImage h).map ((derivedToSheafSingle P j).hom.app T) ≫
            (derivedInverseImageSingle h j).hom.app _ ≫
            (DerivedCategory.singleFunctor _ j).map
              ((Scheme.Hom.toSheafPullbackComparison h).app T ≫
                (SheafOfModules.toSheaf P'.ringCatSheaf).map θ.hom) := by
  classical
  let c : ComplexShape ℤ := ComplexShape.up ℤ
  let ShP := Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}
  let ShP' := Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}
  let TP : P.Modules ⥤ ShP := toSheafForget P
  let TP' : P'.Modules ⥤ ShP' := toSheafForget P'
  let Ih : ShP ⥤ ShP' := sheafPullbackFun h
  haveI : TP.Additive := toSheafForget_additive P
  haveI : Limits.PreservesFiniteLimits TP := toSheafForget_preservesFiniteLimits P
  haveI : Limits.PreservesFiniteColimits TP := toSheafForget_preservesFiniteColimits P
  haveI : TP.PreservesZeroMorphisms := toSheafForget_preservesZeroMorphisms P
  haveI : TP'.Additive := toSheafForget_additive P'
  haveI : Limits.PreservesFiniteLimits TP' := toSheafForget_preservesFiniteLimits P'
  haveI : Limits.PreservesFiniteColimits TP' := toSheafForget_preservesFiniteColimits P'
  haveI : TP'.PreservesZeroMorphisms := toSheafForget_preservesZeroMorphisms P'
  haveI : Ih.Additive := sheafPullbackFun_additive h
  haveI : Limits.PreservesFiniteLimits Ih := sheafPullbackFun_preservesFiniteLimits h
  haveI : Limits.PreservesFiniteColimits Ih := sheafPullbackFun_preservesFiniteColimits h
  haveI : Ih.PreservesZeroMorphisms := sheafPullbackFun_preservesZeroMorphisms h
  let Ph : P.Modules ⥤ P'.Modules := Scheme.Modules.pullback h
  let QP : CochainComplex P.Modules ℤ ⥤ DerivedCategory P.Modules :=
    DerivedCategory.Q (C := P.Modules)
  let QP' : CochainComplex P'.Modules ℤ ⥤ DerivedCategory P'.Modules :=
    DerivedCategory.Q (C := P'.Modules)
  let QShP : CochainComplex ShP ℤ ⥤ DerivedCategory ShP :=
    DerivedCategory.Q (C := ShP)
  let QShP' : CochainComplex ShP' ℤ ⥤ DerivedCategory ShP' :=
    DerivedCategory.Q (C := ShP')
  let Fp : CochainComplex P.Modules ℤ ⥤ DerivedCategory P'.Modules :=
    Ph.mapHomologicalComplex c ⋙ QP'
  let W : MorphismProperty (CochainComplex P.Modules ℤ) :=
    HomologicalComplex.quasiIso P.Modules c
  let Lh : DerivedCategory P.Modules ⥤ DerivedCategory P'.Modules := L[h]
  let αh : QP ⋙ Lh ⟶ Fp :=
    Functor.totalLeftDerivedCounit Fp QP W
  let fTP := derivedToSheafFactor P
  let fIh := derivedInverseImageFactor h
  let fTP' := derivedToSheafFactor P'
  let comp1 := Functor.mapHomologicalComplexCompIso (Iso.refl (TP ⋙ Ih)) c
  let comp2 := Functor.mapHomologicalComplexCompIso (Iso.refl (Ph ⋙ TP')) c
  let cmp : TP ⋙ Ih ⟶ Ph ⋙ TP' := Scheme.Hom.toSheafPullbackComparison h
  let srcIso : QP ⋙ (derivedToSheaf P ⋙ derivedInverseImage h) ≅
      ((TP ⋙ Ih).mapHomologicalComplex c) ⋙ QShP' :=
    (Functor.associator QP (derivedToSheaf P) (derivedInverseImage h)).symm ≪≫
    Functor.isoWhiskerRight fTP (derivedInverseImage h) ≪≫
    (Functor.associator (TP.mapHomologicalComplex c) QShP (derivedInverseImage h)) ≪≫
    Functor.isoWhiskerLeft (TP.mapHomologicalComplex c) fIh ≪≫
    (Functor.associator (TP.mapHomologicalComplex c)
      (Ih.mapHomologicalComplex c) QShP').symm ≪≫
    Functor.isoWhiskerRight comp1 QShP'
  let tgtIso : Fp ⋙ derivedToSheaf P' ≅
      ((Ph ⋙ TP').mapHomologicalComplex c) ⋙ QShP' :=
    (Functor.associator (Ph.mapHomologicalComplex c) QP' (derivedToSheaf P')) ≪≫
    Functor.isoWhiskerLeft (Ph.mapHomologicalComplex c) fTP' ≪≫
    (Functor.associator (Ph.mapHomologicalComplex c)
      (TP'.mapHomologicalComplex c) QShP').symm ≪≫
    Functor.isoWhiskerRight comp2 QShP'
  let β : QP ⋙ (derivedToSheaf P ⋙ derivedInverseImage h) ⟶
      Fp ⋙ derivedToSheaf P' :=
    srcIso.hom ≫
      Functor.whiskerRight (NatTrans.mapHomologicalComplex cmp c) QShP' ≫
      tgtIso.inv
  let LF : DerivedCategory P.Modules ⥤ DerivedCategory ShP' :=
    Lh ⋙ derivedToSheaf P'
  let αcomp : QP ⋙ LF ⟶ Fp ⋙ derivedToSheaf P' :=
    (Functor.associator QP Lh (derivedToSheaf P')).inv ≫
      Functor.whiskerRight αh (derivedToSheaf P')
  have hLF : LF.IsLeftDerivedFunctor αcomp W := by
    have hspec := (Scheme.Modules.hasAbsoluteLeftDerivedPullback h).choose_spec
    exact hspec.1 (G := derivedToSheaf P')
  let η : derivedToSheaf P ⋙ derivedInverseImage h ⟶ LF :=
    Functor.leftDerivedLift LF αcomp W
      (derivedToSheaf P ⋙ derivedInverseImage h) β
  refine ⟨η, ?_⟩
  intro j T T' θ
  let X : CochainComplex P.Modules ℤ :=
    (CochainComplex.singleFunctor P.Modules j).obj T
  let Xh : CochainComplex P'.Modules ℤ :=
    (CochainComplex.singleFunctor P'.Modules j).obj (Ph.obj T)
  let TPsh : CochainComplex ShP ℤ :=
    (CochainComplex.singleFunctor ShP j).obj (TP.obj T)
  let s1 : (Ph.mapHomologicalComplex c).obj X ⟶ Xh :=
    (HomologicalComplex.singleMapHomologicalComplex Ph c j).hom.app T
  let s1inv : Xh ⟶ (Ph.mapHomologicalComplex c).obj X :=
    (HomologicalComplex.singleMapHomologicalComplex Ph c j).inv.app T
  let s2 : (TP'.mapHomologicalComplex c).obj Xh ⟶
      (CochainComplex.singleFunctor ShP' j).obj (TP'.obj (Ph.obj T)) :=
    (HomologicalComplex.singleMapHomologicalComplex TP' c j).hom.app (Ph.obj T)
  let s2inv : (CochainComplex.singleFunctor ShP' j).obj (TP'.obj (Ph.obj T)) ⟶
      (TP'.mapHomologicalComplex c).obj Xh :=
    (HomologicalComplex.singleMapHomologicalComplex TP' c j).inv.app (Ph.obj T)
  let s1' : (TP.mapHomologicalComplex c).obj X ⟶ TPsh :=
    (HomologicalComplex.singleMapHomologicalComplex TP c j).hom.app T
  let s2I : (Ih.mapHomologicalComplex c).obj TPsh ⟶
      (CochainComplex.singleFunctor ShP' j).obj (Ih.obj (TP.obj T)) :=
    (HomologicalComplex.singleMapHomologicalComplex Ih c j).hom.app (TP.obj T)
  let Ksh0 : ShP' ⥤ CochainComplex ShP' ℤ := CochainComplex.singleFunctor ShP' j
  let Ksh : ShP' ⥤ DerivedCategory ShP' := DerivedCategory.singleFunctor ShP' j
  let eP := derivedToSheafSingle P j
  let eP' := derivedToSheafSingle P' j
  let eI := derivedInverseImageSingle h j
  let cmpM := NatTrans.mapHomologicalComplex cmp c
  have hX : (D[P, j]).obj T = QP.obj X := rfl
  have hsingle : isSchemeAffinePullSingle h j θ =
      αh.app X ≫ QP'.map
        (s1 ≫ (CochainComplex.singleFunctor P'.Modules j).map θ.hom) := by
    simpa [s1, X, Xh, αh, Fp, QP', QP, W, Ph, c] using
      (isSchemeAffinePullSingle_eq h j θ)
  have hαcomp : αcomp.app X = (derivedToSheaf P').map (αh.app X) := by
    dsimp only [αcomp]
    rw [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
      Category.id_comp]
  have hfac : η.app (QP.obj X) ≫ (derivedToSheaf P').map (αh.app X) = β.app X := by
    have h := Functor.leftDerived_fac_app LF αcomp W
      (derivedToSheaf P ⋙ derivedInverseImage h) β X
    rw [hαcomp] at h
    exact h
  have hfacD : η.app ((D[P, j]).obj T) ≫ (derivedToSheaf P').map (αh.app X) =
      β.app X := hfac
  have hnat_theta :
      (derivedToSheaf P').map
          (QP'.map ((CochainComplex.singleFunctor P'.Modules j).map θ.hom)) ≫
        eP'.hom.app T' =
      eP'.hom.app (Ph.obj T) ≫ Ksh.map (TP'.map θ.hom) := by
    have h := eP'.hom.naturality θ.hom
    convert h using 1 <;> rfl
  have heP : eP.hom.app T = fTP.hom.app X ≫ QShP.map s1' := by
    simpa only [eP, fTP, s1', X, QShP, TP, ShP, c] using
      derivedToSheafSingle_hom_app P j T
  have heS : eP'.hom.app (Ph.obj T) = fTP'.hom.app Xh ≫ QShP'.map s2 := by
    simpa only [eP', fTP', s2, Xh, QShP', TP', ShP', c] using
      derivedToSheafSingle_hom_app P' j (Ph.obj T)
  have heI : eI.hom.app (TP.obj T) = fIh.hom.app TPsh ≫ QShP'.map s2I := by
    simpa only [eI, fIh, s2I, TPsh, QShP', Ih, TP, ShP, ShP', c] using
      derivedInverseImageSingle_hom_app h j (TP.obj T)
  have hcomp1_hom_inv : comp1.hom.app X ≫ comp1.inv.app X = 𝟙 _ := by
    have h := congrArg (fun τ => τ.app X) comp1.hom_inv_id
    simpa only [NatTrans.comp_app, NatTrans.id_app] using h
  have hcomp2_hom_inv : comp2.hom.app X ≫ comp2.inv.app X = 𝟙 _ := by
    have h := congrArg (fun τ => τ.app X) comp2.hom_inv_id
    simpa only [NatTrans.comp_app, NatTrans.id_app] using h
  have hcomp2_inv_hom : comp2.inv.app X ≫ comp2.hom.app X = 𝟙 _ := by
    have h := congrArg (fun τ => τ.app X) comp2.inv_hom_id
    simpa only [NatTrans.comp_app, NatTrans.id_app] using h
  have hs2_hom_inv : s2 ≫ s2inv = 𝟙 _ := by
    have h := congrArg (fun τ => τ.app (Ph.obj T))
      (HomologicalComplex.singleMapHomologicalComplex TP' c j).hom_inv_id
    simpa only [NatTrans.comp_app, NatTrans.id_app, s2, s2inv, Xh,
      CochainComplex.singleFunctor, Functor.comp_obj] using h
  have hs2_inv_hom : s2inv ≫ s2 = 𝟙 _ := by
    have h := congrArg (fun τ => τ.app (Ph.obj T))
      (HomologicalComplex.singleMapHomologicalComplex TP' c j).inv_hom_id
    simpa only [NatTrans.comp_app, NatTrans.id_app, s2, s2inv, Xh,
      CochainComplex.singleFunctor, Functor.comp_obj] using h
  have hs1_hom_inv : s1 ≫ s1inv = 𝟙 _ := by
    have h := congrArg (fun τ => τ.app T)
      (HomologicalComplex.singleMapHomologicalComplex Ph c j).hom_inv_id
    simpa only [NatTrans.comp_app, NatTrans.id_app, s1, s1inv, X,
      CochainComplex.singleFunctor, Functor.comp_obj] using h
  have hs1_inv_hom : s1inv ≫ s1 = 𝟙 _ := by
    have h := congrArg (fun τ => τ.app T)
      (HomologicalComplex.singleMapHomologicalComplex Ph c j).inv_hom_id
    simpa only [NatTrans.comp_app, NatTrans.id_app, s1, s1inv, X, Xh,
      CochainComplex.singleFunctor, Functor.comp_obj] using h
  have hs1m_hom_inv :
      (TP'.mapHomologicalComplex c).map s1 ≫ (TP'.mapHomologicalComplex c).map s1inv = 𝟙 _ := by
    simp only [← Functor.map_comp, hs1_hom_inv, CategoryTheory.Functor.map_id]
  have hs1m_inv_hom :
      (TP'.mapHomologicalComplex c).map s1inv ≫ (TP'.mapHomologicalComplex c).map s1 = 𝟙 _ := by
    simp only [← Functor.map_comp, hs1_inv_hom, CategoryTheory.Functor.map_id]
  have hR1 :
      (HomologicalComplex.singleMapHomologicalComplex (TP ⋙ Ih) c j).hom.app T =
        comp1.inv.app X ≫ (Ih.mapHomologicalComplex c).map s1' ≫ s2I := by
    have h := HomologicalComplex.singleMapHomologicalComplex_comp_hom_app
      (F := TP) (F' := Ih) (c := c) (j := j) (X := T)
    simpa [comp1, s1', s2I, X, TPsh] using h
  have hR2 :
      (HomologicalComplex.singleMapHomologicalComplex (Ph ⋙ TP') c j).hom.app T =
        comp2.inv.app X ≫ (TP'.mapHomologicalComplex c).map s1 ≫ s2 := by
    have h := HomologicalComplex.singleMapHomologicalComplex_comp_hom_app
      (F := Ph) (F' := TP') (c := c) (j := j) (X := T)
    simpa [comp2, s1, s2, X, Xh] using h
  have hR2inv :
      (HomologicalComplex.singleMapHomologicalComplex (Ph ⋙ TP') c j).inv.app T =
        s2inv ≫ (TP'.mapHomologicalComplex c).map s1inv ≫ comp2.hom.app X := by
    let J := HomologicalComplex.singleMapHomologicalComplex (Ph ⋙ TP') c j
    have hJ_inv_hom : J.inv.app T ≫ J.hom.app T = 𝟙 _ := by
      have h := congrArg (fun τ => τ.app T) J.inv_hom_id
      simpa only [NatTrans.comp_app, NatTrans.id_app] using h
    let P : (CochainComplex.singleFunctor ShP' j).obj (TP'.obj (Ph.obj T)) ⟶
        ((Ph ⋙ TP').mapHomologicalComplex c).obj X :=
      s2inv ≫ (TP'.mapHomologicalComplex c).map s1inv ≫ comp2.hom.app X
    have h1 : J.hom.app T ≫ P = 𝟙 _ := by
      have hJ : J.hom.app T =
          comp2.inv.app X ≫ (TP'.mapHomologicalComplex c).map s1 ≫ s2 := hR2
      rw [hJ]
      dsimp only [P]
      simp only [Category.assoc]
      have hc2 :
          s2 ≫ s2inv ≫ (TP'.mapHomologicalComplex c).map s1inv ≫ comp2.hom.app X =
            (TP'.mapHomologicalComplex c).map s1inv ≫ comp2.hom.app X := by
        rw [← Category.assoc, hs2_hom_inv, Category.id_comp]
      have hc1 :
          (TP'.mapHomologicalComplex c).map s1 ≫
              (TP'.mapHomologicalComplex c).map s1inv ≫ comp2.hom.app X =
            comp2.hom.app X := by
        rw [← Category.assoc, hs1m_hom_inv, Category.id_comp]
      rw [hc2, hc1, hcomp2_inv_hom]
      rfl
    have h2 : P = J.inv.app T := by
      calc
        P = 𝟙 _ ≫ P := (Category.id_comp _).symm
        _ = (J.inv.app T ≫ J.hom.app T) ≫ P := by
          rw [hJ_inv_hom]
          rfl
        _ = J.inv.app T ≫ (J.hom.app T ≫ P) := Category.assoc _ _ _
        _ = J.inv.app T ≫ 𝟙 _ := by rw [h1]
        _ = J.inv.app T := Category.comp_id _
    exact h2.symm
  have hcmpM_app : cmpM.app X =
      (HomologicalComplex.singleMapHomologicalComplex (TP ⋙ Ih) c j).hom.app T ≫
        Ksh0.map (cmp.app T) ≫
        (HomologicalComplex.singleMapHomologicalComplex (Ph ⋙ TP') c j).inv.app T := by
    have h := HomologicalComplex.natTransMapHomologicalComplex_app_single_obj
      (F := TP ⋙ Ih) (G := Ph ⋙ TP') (τ := cmp) (c := c) (j := j) (X := T)
    simpa [cmpM, X, Ksh0] using h
  have hinner :
      comp1.hom.app X ≫ cmpM.app X ≫ comp2.inv.app X =
        (Ih.mapHomologicalComplex c).map s1' ≫ s2I ≫
          Ksh0.map (cmp.app T) ≫ s2inv ≫ (TP'.mapHomologicalComplex c).map s1inv := by
    calc
      comp1.hom.app X ≫ cmpM.app X ≫ comp2.inv.app X =
          (comp1.hom.app X ≫ comp1.inv.app X) ≫
            ((Ih.mapHomologicalComplex c).map s1' ≫ s2I ≫
              Ksh0.map (cmp.app T) ≫ s2inv ≫
              (TP'.mapHomologicalComplex c).map s1inv ≫
              (comp2.hom.app X ≫ comp2.inv.app X)) := by
        rw [hcmpM_app, hR1, hR2inv]
        simp only [Category.assoc]
      _ = (Ih.mapHomologicalComplex c).map s1' ≫ s2I ≫
          Ksh0.map (cmp.app T) ≫ s2inv ≫
          (TP'.mapHomologicalComplex c).map s1inv := by
        rw [hcomp1_hom_inv, hcomp2_hom_inv]
        simp
  have hβdef : β.app X =
      srcIso.hom.app X ≫ QShP'.map (cmpM.app X) ≫ tgtIso.inv.app X := by
    rfl
  have hsrc : srcIso.hom.app X =
      (derivedInverseImage h).map (fTP.hom.app X) ≫
        fIh.hom.app ((TP.mapHomologicalComplex c).obj X) ≫
        QShP'.map (comp1.hom.app X) := by
    dsimp only [srcIso]
    simp [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Iso.symm_inv,
      Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Category.id_comp, Category.comp_id]
    repeat rw [Category.id_comp]
    repeat rw [Category.comp_id]
  have htgt : tgtIso.inv.app X =
      QShP'.map (comp2.inv.app X) ≫
        fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) := by
    dsimp only [tgtIso]
    simp [Iso.trans_inv, NatTrans.comp_app, Iso.symm_hom, Iso.symm_inv,
      Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
      Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Category.id_comp, Category.comp_id]
    repeat rw [Category.id_comp]
    repeat rw [Category.comp_id]
  have hcombine :
      QShP'.map (comp1.hom.app X) ≫ QShP'.map (cmpM.app X) ≫
          QShP'.map (comp2.inv.app X) =
        QShP'.map (comp1.hom.app X ≫ cmpM.app X ≫ comp2.inv.app X) := by
    rw [← QShP'.map_comp, ← QShP'.map_comp]
  have hcombineS :
      QShP'.map (comp1.hom.app X) ≫ QShP'.map (cmpM.app X) ≫
          QShP'.map (comp2.inv.app X) ≫
          fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) =
        QShP'.map (comp1.hom.app X ≫ cmpM.app X ≫ comp2.inv.app X) ≫
          fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) := by
    calc
      QShP'.map (comp1.hom.app X) ≫ QShP'.map (cmpM.app X) ≫
          QShP'.map (comp2.inv.app X) ≫
          fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) =
          (QShP'.map (comp1.hom.app X) ≫ QShP'.map (cmpM.app X) ≫
            QShP'.map (comp2.inv.app X)) ≫
            fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) := by
        simp only [Category.assoc]
      _ = QShP'.map (comp1.hom.app X ≫ cmpM.app X ≫ comp2.inv.app X) ≫
          fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) := by rw [hcombine]
  have hbeta : β.app X =
      (derivedInverseImage h).map (fTP.hom.app X) ≫
        fIh.hom.app ((TP.mapHomologicalComplex c).obj X) ≫
        QShP'.map ((Ih.mapHomologicalComplex c).map s1' ≫ s2I ≫
          Ksh0.map (cmp.app T) ≫ s2inv ≫
          (TP'.mapHomologicalComplex c).map s1inv) ≫
        fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) := by
    rw [hβdef, hsrc, htgt]
    simp only [Category.assoc]
    rw [hcombineS, hinner]
  have hksh : Ksh.map (cmp.app T) =
      QShP'.map (Ksh0.map (cmp.app T)) := by
    dsimp only [Ksh, Ksh0]
    exact (DerivedCategory.Q_map_single_map (C := ShP') j (cmp.app T)).symm
  have hftpi_nat :
      fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) ≫
          (derivedToSheaf P').map (QP'.map s1) =
        QShP'.map ((TP'.mapHomologicalComplex c).map s1) ≫
          fTP'.inv.app Xh := by
    have h := fTP'.inv.naturality s1
    simpa only [fTP', QShP', QP', s1, Functor.comp_map, Functor.comp_obj] using h.symm
  have hfTP'_inv_hom : fTP'.inv.app Xh ≫ fTP'.hom.app Xh = 𝟙 _ := by
    have h := congrArg (fun τ => τ.app Xh) fTP'.inv_hom_id
    simpa only [NatTrans.comp_app, NatTrans.id_app] using h
  have hnat_s1' :
      (derivedInverseImage h).map (QShP.map s1') ≫ fIh.hom.app TPsh =
        fIh.hom.app ((TP.mapHomologicalComplex c).obj X) ≫
          QShP'.map ((Ih.mapHomologicalComplex c).map s1') := by
    have h := derivedInverseImageFactor_hom_naturality h s1'
    simpa only [fIh, QShP, QShP', TPsh, X, Ih, Functor.comp_map] using h
  have hstepI :
      fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) ≫
        (derivedToSheaf P').map (QP'.map s1) ≫
        fTP'.hom.app Xh ≫ QShP'.map s2 =
      QShP'.map ((TP'.mapHomologicalComplex c).map s1) ≫
        fTP'.inv.app Xh ≫ fTP'.hom.app Xh ≫ QShP'.map s2 := by
    rw [← Category.assoc, hftpi_nat]
    simp only [Category.assoc]
  have hff : fTP'.inv.app Xh ≫ fTP'.hom.app Xh ≫ QShP'.map s2 =
      QShP'.map s2 := by
    rw [← Category.assoc, hfTP'_inv_hom, Category.id_comp]
  have hs1_cancel :
      QShP'.map ((TP'.mapHomologicalComplex c).map s1inv) ≫
        QShP'.map ((TP'.mapHomologicalComplex c).map s1) ≫ QShP'.map s2 =
      QShP'.map s2 := by
    simp only [← Category.assoc, ← Functor.map_comp, hs1m_inv_hom,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hs2_cancel :
      QShP'.map s2inv ≫ QShP'.map s2 = 𝟙 _ := by
    simp only [← Functor.map_comp, hs2_inv_hom, CategoryTheory.Functor.map_id]
  have htail :
      QShP'.map ((Ih.mapHomologicalComplex c).map s1' ≫ s2I ≫
          Ksh0.map (cmp.app T) ≫ s2inv ≫
          (TP'.mapHomologicalComplex c).map s1inv) ≫
        fTP'.inv.app ((Ph.mapHomologicalComplex c).obj X) ≫
        (derivedToSheaf P').map (QP'.map s1) ≫
        fTP'.hom.app Xh ≫ QShP'.map s2 =
      QShP'.map ((Ih.mapHomologicalComplex c).map s1' ≫ s2I ≫
        Ksh0.map (cmp.app T)) := by
    rw [hstepI]
    simp only [Functor.map_comp, Category.assoc]
    rw [hff, hs1_cancel, hs2_cancel]
    have hcomp_id :
        QShP'.map (Ksh0.map (cmp.app T)) ≫
            𝟙 (QShP'.obj ((CochainComplex.singleFunctor ShP' j).obj
              (TP'.obj (Ph.obj T)))) =
          QShP'.map (Ksh0.map (cmp.app T)) := by
      simpa only [Functor.comp_obj, Ksh0] using
        Category.comp_id (QShP'.map (Ksh0.map (cmp.app T)))
    rw [hcomp_id]
  have hnat_s1'_assoc :
      (derivedInverseImage h).map (QShP.map s1') ≫ fIh.hom.app TPsh ≫
          QShP'.map s2I ≫ QShP'.map (Ksh0.map (cmp.app T)) =
        fIh.hom.app ((TP.mapHomologicalComplex c).obj X) ≫
          QShP'.map ((Ih.mapHomologicalComplex c).map s1') ≫ QShP'.map s2I ≫
          QShP'.map (Ksh0.map (cmp.app T)) := by
    rw [← Category.assoc, hnat_s1', Category.assoc]
  have hcore :
      β.app X ≫ (derivedToSheaf P').map (QP'.map s1) ≫
          eP'.hom.app (Ph.obj T) =
        (derivedInverseImage h).map (eP.hom.app T) ≫ eI.hom.app (TP.obj T) ≫
          Ksh.map (cmp.app T) := by
    rw [hbeta, heS]
    simp only [Category.assoc]
    rw [htail]
    conv_rhs => rw [heP, heI, hksh, Functor.map_comp]
    simp only [Category.assoc]
    rw [hnat_s1'_assoc]
    simp only [← Functor.map_comp]
  have hleft_eq :
      η.app ((D[P, j]).obj T) ≫ (derivedToSheaf P').map (αh.app X) ≫
          (derivedToSheaf P').map (QP'.map s1) ≫ eP'.hom.app (Ph.obj T) =
        (derivedInverseImage h).map (eP.hom.app T) ≫ eI.hom.app (TP.obj T) ≫
          Ksh.map (cmp.app T) := by
    simp only [← Category.assoc]
    rw [hfacD]
    simp only [Category.assoc]
    rw [hcore]
  rw [hsingle]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hnat_theta]
  change η.app ((D[P, j]).obj T) ≫ (derivedToSheaf P').map (αh.app X) ≫
      (derivedToSheaf P').map (QP'.map s1) ≫ eP'.hom.app (Ph.obj T) ≫
      Ksh.map (TP'.map θ.hom) =
    (derivedInverseImage h).map ((derivedToSheafSingle P j).hom.app T) ≫
      (derivedInverseImageSingle h j).hom.app (TP.obj T) ≫
      Ksh.map (cmp.app T ≫ TP'.map θ.hom)
  have hmap :
      Ksh.map (cmp.app T) ≫ Ksh.map (TP'.map θ.hom) =
        Ksh.map (cmp.app T ≫ TP'.map θ.hom) :=
    (Ksh.map_comp _ _).symm
  calc
    η.app ((D[P, j]).obj T) ≫ (derivedToSheaf P').map (αh.app X) ≫
        (derivedToSheaf P').map (QP'.map s1) ≫ eP'.hom.app (Ph.obj T) ≫
        Ksh.map (TP'.map θ.hom) =
        (η.app ((D[P, j]).obj T) ≫ (derivedToSheaf P').map (αh.app X) ≫
          (derivedToSheaf P').map (QP'.map s1) ≫ eP'.hom.app (Ph.obj T)) ≫
          Ksh.map (TP'.map θ.hom) := by simp only [Category.assoc]
    _ = ((derivedInverseImage h).map (eP.hom.app T) ≫ eI.hom.app (TP.obj T) ≫
          Ksh.map (cmp.app T)) ≫ Ksh.map (TP'.map θ.hom) := by rw [hleft_eq]
    _ = (derivedInverseImage h).map (eP.hom.app T) ≫ eI.hom.app (TP.obj T) ≫
          Ksh.map (cmp.app T) ≫ Ksh.map (TP'.map θ.hom) := by
        simp only [Category.assoc]
    _ = (derivedInverseImage h).map ((derivedToSheafSingle P j).hom.app T) ≫
          (derivedInverseImageSingle h j).hom.app (TP.obj T) ≫
          Ksh.map (cmp.app T ≫ TP'.map θ.hom) := by
        rw [hmap]

end HodgeAtoms
