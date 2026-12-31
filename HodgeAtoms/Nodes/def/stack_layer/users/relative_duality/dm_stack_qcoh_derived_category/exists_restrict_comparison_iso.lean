module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.assoc_sheaf_unit_app_toSheafify
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.assoc_sheaf_pullback_freeobj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.exists_restrict_cokernel_transport
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Presheaf.FreeYoneda
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

set_option backward.isDefEq.respectTransparency false in
/-- Auxiliary: the slice unit maps at the terminal object. -/
private theorem existsRestrict_sigmaAux
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (MV : ModuleCat.{v} (R.obj.obj (op V)))
    (extendM : ModuleCat.{v} (R.obj.obj (op V)))
    (PC : PresheafOfModules.{v} R.obj)
    (ePb : (PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).obj PC ≅
      (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj
        ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)) :
    ∃ (PSmv : PresheafOfModules.{v} (R.over V).obj)
      (σ'MV : MV ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj
        ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV)).obj
        (op (Over.mk (𝟙 V))))
      (σ'ext : extendM ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj
        ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)).obj
        (op (Over.mk (𝟙 V))))
      (hσiso : IsIso σ'ext) (heiso : IsIso (ePb.inv.app (op (Over.mk (𝟙 V)))))
      (uExtIso : extendM ≅ PC.obj (op V)),
      (uExtIso = (@asIso _ _ _ _ σ'ext hσiso) ≪≫
        (@asIso _ _ _ _ (ePb.inv.app (op (Over.mk (𝟙 V)))) heiso)) ∧
      (σ'MV = (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV)).app (op (Over.mk (𝟙 V))) ≫
        (ModuleCat.restrictScalarsId' (((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj).app (op (Over.mk (𝟙 V)))).hom (by
          rw [constantPresheafAdj_counit_app_app,
            show Over.mkIdTerminal.{v, v}.from (Over.mk (𝟙 V)) = 𝟙 _ from Over.mkIdTerminal.{v, v}.hom_ext _ _, op_id]; simp; rfl)).hom.app _)) ∧
      (PSmv = (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj
        ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV)) ∧
      (∀ x : extendM, σ'ext x =
        ((((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
          (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app
            (R.over V).obj)).unit.app
          ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
            (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
            Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj
            extendM)).app (op (Over.mk (𝟙 V)))) x)) := by
  set adjS := PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj) with hadjSdef
  set PSmv : PresheafOfModules.{v} (R.over V).obj :=
    (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj
      ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
        (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
        Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV) with hPSmvdef
  set unitSMV : (PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
        (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
        Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV ⟶
      (PresheafOfModules.pushforward (F := 𝟭 (Over V)) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj PSmv :=
    adjS.unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
        (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
        Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV) with hunitSMVdef
  set σ'MV : MV ⟶ PSmv.obj (op (Over.mk (𝟙 V))) :=
    unitSMV.app (op (Over.mk (𝟙 V))) ≫
      (ModuleCat.restrictScalarsId' (((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj).app (op (Over.mk (𝟙 V)))).hom (by
        rw [constantPresheafAdj_counit_app_app,
          show Over.mkIdTerminal.{v, v}.from (Over.mk (𝟙 V)) = 𝟙 _ from Over.mkIdTerminal.{v, v}.hom_ext _ _, op_id]; simp; rfl)).hom.app _
    with hσ'MVdef
  set unitSext : (PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
        (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
        Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM ⟶
      (PresheafOfModules.pushforward (F := 𝟭 (Over V)) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj
        ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
            (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
            Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj extendM)) :=
    adjS.unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
        (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
        Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM) with hunitSextdef
  set σ'ext : extendM ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj
        ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V))))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)).obj
        (op (Over.mk (𝟙 V))) :=
    unitSext.app (op (Over.mk (𝟙 V))) ≫
      (ModuleCat.restrictScalarsId' (((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj).app (op (Over.mk (𝟙 V)))).hom (by
        rw [constantPresheafAdj_counit_app_app,
          show Over.mkIdTerminal.{v, v}.from (Over.mk (𝟙 V)) = 𝟙 _ from Over.mkIdTerminal.{v, v}.hom_ext _ _, op_id]; simp; rfl)).hom.app _
    with hσ'extdef
  haveI hisoσ'ext : IsIso σ'ext := by
    obtain ⟨hiso, -⟩ := assocSheaf_unit_app_eq_toSheafify (R.over V) Over.mkIdTerminal.{v, v} extendM
    simp only [hσ'extdef, hunitSextdef, hadjSdef]
    exact hiso
  haveI heiso : IsIso (ePb.inv.app (op (Over.mk (𝟙 V)))) :=
    ⟨⟨ePb.hom.app _, by
      rw [← PresheafOfModules.comp_app, Iso.inv_hom_id]
      rfl, by
      rw [← PresheafOfModules.comp_app, Iso.hom_inv_id]
      rfl⟩⟩
  set uExtIso : extendM ≅ PC.obj (op V) :=
    (asIso σ'ext) ≪≫ (asIso (ePb.inv.app (op (Over.mk (𝟙 V))))) with huExtIsodef
  exact ⟨PSmv, σ'MV, σ'ext, inferInstance, inferInstance, uExtIso, huExtIsodef, hσ'MVdef, hPSmvdef, fun x => rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_hpres_aux
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (F : SheafOfModules.{v} R)
    (M : ModuleCat.{v} (R.obj.obj (op T)))
    (KT : Type v)
    (φC : (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)) ⟶ R.obj)
    (φS : (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)) ⟶ (R.over V).obj)
    [PreservesColimitsOfSize.{v, v}
      (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
        (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
        Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))))]
    [PreservesColimitsOfSize.{v, v}
      (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
        (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
        Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))))]
    [PreservesColimitsOfSize.{v, v} (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC)]
    [PreservesColimitsOfSize.{v, v}
      (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS)]
    [PreservesColimitsOfSize.{v, v}
      ((PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) :
        PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj)]
    [(PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
      (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
      Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).PreservesZeroMorphisms]
    [(PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
      (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
      Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).PreservesZeroMorphisms]
    [(PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).PreservesZeroMorphisms]
    [(PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).PreservesZeroMorphisms]
    [((PresheafOfModules.pushforward (F := Over.forget V)
      (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) :
        PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).PreservesZeroMorphisms]
    (pT : (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))) ⟶ M)
    (hpTdef : pT = ModuleCat.ofHom (Finsupp.linearCombination (R.obj.obj (op T)) (fun m : ↥M => m)))
    (freeKT : ModuleCat.{v} (R.obj.obj (op T)))
    (dT : freeKT ⟶ (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))
    (freeKV : ModuleCat.{v} (R.obj.obj (op V)))
    (dV : freeKV ⟶ (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))))
    (eMC : cokernel dT ≅ M)
    (heMCfac : cokernel.π dT ≫ eMC.hom = pT)
    (extendM : ModuleCat.{v} (R.obj.obj (op V)))
    (hextendMdef : extendM = cokernel dV)
    (FMS : (PresheafOfModules.freeObj (R := (R.over V).obj)
        ((Functor.const (Over V)ᵒᵖ).obj KT)) ⟶
      (PresheafOfModules.freeObj (R := (R.over V).obj)
        ((Functor.const (Over V)ᵒᵖ).obj ↥M)))
    (isoResI : (PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).obj
        (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj ↥M)) ≅
      (PresheafOfModules.freeObj (R := (R.over V).obj)
        ((Functor.const (Over V)ᵒᵖ).obj ↥M)))
    (isoResI_hom_app : ∀ (W : (Over V)ᵒᵖ)
        (x : ((PresheafOfModules.pushforward (F := Over.forget V)
          (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).obj
          (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj ↥M))).obj W),
      isoResI.hom.app W x = x)
    (τIS : (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
        ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj
          (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V)))) ≅
      (PresheafOfModules.freeObj (R := (R.over V).obj)
        ((Functor.const (Over V)ᵒᵖ).obj ↥M)))
    (τKS : (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
        ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj freeKV) ≅
      (PresheafOfModules.freeObj (R := (R.over V).obj)
        ((Functor.const (Over V)ᵒᵖ).obj KT)))
    (τIC : (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
        ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
          (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
          Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj
          (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T)))) ≅
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj ↥M)))
    (isoConstITC : (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
        (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
        Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj
        (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))) ≅
      (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
        ((Functor.const Cᵒᵖ).obj ↥M)))
    (isoConstIVS : (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
        (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
        Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj
        (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))) ≅
      (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
        ((Functor.const (Over V)ᵒᵖ).obj ↥M)))
    (eIC : (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
        (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
          ((Functor.const Cᵒᵖ).obj ↥M)) ≅
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj ↥M)))
    (eIS : (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
        (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
          ((Functor.const (Over V)ᵒᵖ).obj ↥M)) ≅
      (PresheafOfModules.freeObj (R := (R.over V).obj)
        ((Functor.const (Over V)ᵒᵖ).obj ↥M)))
    (hτISdef : τIS = (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).mapIso isoConstIVS) ≪≫ eIS))
    (hτICdef : τIC = (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).mapIso isoConstITC) ≪≫ eIC))
    (isoResI2 : (PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).obj
        ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
            (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
            Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj
            (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))) ≅
      (PresheafOfModules.freeObj (R := (R.over V).obj)
        ((Functor.const (Over V)ᵒᵖ).obj ↥M)))
    (isoResK2 : (PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).obj
        ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
            (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
            Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj freeKT)) ≅
      (PresheafOfModules.freeObj (R := (R.over V).obj)
        ((Functor.const (Over V)ᵒᵖ).obj KT)))
    (hisoResI2def : isoResI2 = ((PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).mapIso τIC ≪≫ isoResI))
    (isoConstITC_hom_app : ∀ (W : Cᵒᵖ)
        (x : ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
          (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
          Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj
          (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T)))).obj W),
        isoConstITC.hom.app W x = x)
    (isoConstIVS_hom_app : ∀ (W : (Over V)ᵒᵖ)
        (x : ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj
          (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V)))).obj W),
        isoConstIVS.hom.app W x = x)
    (unit_pullback_map_app : ∀ {D : Type v} [SmallCategory D]
        {S₀ R₀ : Dᵒᵖ ⥤ RingCat.{v}} (φ : S₀ ⟶ R₀) {P Q : PresheafOfModules.{v} S₀}
        (g : P ⟶ Q) (X : D) (x : P.obj (op X)),
        ((PresheafOfModules.pullback (F := 𝟭 D) φ).map g).app (op X)
            (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 D) φ).unit.app P).app
              (op X) x) =
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 D) φ).unit.app Q).app
            (op X)) (g.app (op X) x))
    (genC : ∀ (X : C) (y : ↥M →₀ R.obj.obj (op T)),
        eIC.hom.app (op X)
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
            (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
              ((Functor.const Cᵒᵖ).obj ↥M))).app (op X) y) =
          Finsupp.mapRange (φC.app (op X)).hom (map_zero _) y)
    (genS : ∀ (X : Over V) (y : ↥M →₀ R.obj.obj (op V)),
        eIS.hom.app (op X)
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).unit.app
            (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
              ((Functor.const (Over V)ᵒᵖ).obj ↥M))).app (op X) y) =
          Finsupp.mapRange (φS.app (op X)).hom (map_zero _) y)
    (h1C : ((PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).map
        ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
            (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
            Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))) ≫ isoResI2.hom =
      isoResK2.hom ≫ FMS)
    (h1S : (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
            (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
            Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV) ≫ τIS.hom =
        τKS.hom ≫ FMS)
    (isoPresC : (PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).obj
        ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
            (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
            Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj M)) ≅
      cokernel FMS)
    (isoPresS : (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
        ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (cokernel dV)) ≅
      cokernel FMS)
    (ePb : (PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).obj
        ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
            (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
            Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj M)) ≅
      (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
        ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (cokernel dV)))
    (hePbdef : ePb = isoPresC ≪≫ isoPresS.symm)
    (hisoPresCdef : isoPresC = ((PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).mapIso
        (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).mapIso
          (((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
              (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
              Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).mapIso eMC).symm ≪≫
            PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
              (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
              Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) dT)) ≪≫
          PreservesCokernel.iso (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC)
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
              (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
              Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))) ≪≫
        PreservesCokernel.iso (PresheafOfModules.pushforward (F := Over.forget V)
          (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv)
          ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
              (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
              Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)) ≪≫
        HasColimit.isoOfNatIso (parallelPairIsoMk isoResK2 isoResI2 h1C (by simp) :
          parallelPair (((PresheafOfModules.pushforward (F := Over.forget V)
            (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).map
            ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
                (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
                Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)))) 0 ≅
          parallelPair FMS 0))
    (hisoPresSdef : isoPresS = ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).mapIso
        (PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))) dV)) ≪≫
        PreservesCokernel.iso (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS)
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
            (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
            Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV) ≪≫
        HasColimit.isoOfNatIso (parallelPairIsoMk τKS τIS h1S (by simp) :
          parallelPair ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
              (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
              Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV)) 0 ≅
          parallelPair FMS 0))
    (σ'ext : cokernel dV ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
        ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (cokernel dV))).obj
        (op (Over.mk (𝟙 V))))
    (hσext_eq : ∀ x : (cokernel dV : ModuleCat.{v} (R.obj.obj (op V))), σ'ext x =
      (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
        (R := (R.over V).obj) φS).unit.app
        ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V))
          (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) :
          Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (cokernel dV))).app
        (op (Over.mk (𝟙 V)))) x)
    (unitC : (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
        (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
        Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj M ⟶
      (PresheafOfModules.pushforward (F := 𝟭 C) φC).obj
        ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
            (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
            Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj M)))
    (hunitCdef : unitC = (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
      ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T))
        (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) :
        Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj M)) :
    (∀ m : ↥M, ePb.inv.app (op (Over.mk (𝟙 V)))
      (σ'ext (cokernel.π dV (Finsupp.single m 1))) = unitC.app (op V) m) := by
  have hResPdef : ((PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) :
        PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj) =
      (PresheafOfModules.pushforward (F := Over.forget V)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) := rfl
  have hpres₀ : ∀ m : ↥M, ePb.inv.app (op (Over.mk (𝟙 V)))
      (σ'ext (cokernel.π dV (Finsupp.single m 1))) = unitC.app (op V) m := by
    intro m
    have hpT : pT (Finsupp.single m 1) = m := by
      rw [hpTdef]
      change Finsupp.linearCombination (R.obj.obj (op T)) (fun m => m)
        (Finsupp.single m 1) = m
      rw [Finsupp.linearCombination_single, one_smul]
    have eMCinv_gen : eMC.inv m = cokernel.π dT (Finsupp.single m 1) := by
      have hinj : Function.Injective eMC.hom := by
        intro a b hab
        have h := congrArg eMC.inv hab
        simpa [← ModuleCat.comp_apply, Iso.hom_inv_id eMC] using h
      apply hinj
      have h1 : eMC.hom (eMC.inv m) = m := by
        have h := congrArg (fun (k : M ⟶ M) => k m) (Iso.inv_hom_id eMC)
        simpa [ModuleCat.comp_apply] using h
      have h2 : eMC.hom (cokernel.π dT (Finsupp.single m 1)) = m := by
        have h := congrArg (fun (k : (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))) ⟶ M) =>
          k (Finsupp.single m 1)) heMCfac
        rw [ModuleCat.comp_apply] at h
        exact h.trans hpT
      rw [h1, h2]
    have hinjC : Function.Injective (isoPresC.hom.app (op (Over.mk (𝟙 V)))) := by
      intro a b hab
      have h := congrArg (isoPresC.inv.app (op (Over.mk (𝟙 V)))) hab
      simpa [← ModuleCat.comp_apply, ← PresheafOfModules.comp_app,
        Iso.hom_inv_id isoPresC] using h
    apply hinjC
    have hL : isoPresC.hom.app (op (Over.mk (𝟙 V)))
        (ePb.inv.app (op (Over.mk (𝟙 V))) (σ'ext (cokernel.π dV (Finsupp.single m 1)))) =
        isoPresS.hom.app (op (Over.mk (𝟙 V)))
          (σ'ext (cokernel.π dV (Finsupp.single m 1))) := by
      simp [hePbdef, ← ModuleCat.comp_apply, ← PresheafOfModules.comp_app,
        Iso.hom_inv_id isoPresC]
    rw [hL]
    have hiso1S : (PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))) dV).hom.app
          (op (Over.mk (𝟙 V))) (cokernel.π dV (Finsupp.single m 1)) =
        (cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV)).app (op (Over.mk (𝟙 V)))
          (Finsupp.single m 1) := by
      have h := congrArg (fun (k : (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))) ⟶
          cokernel ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV)) =>
        k.app (op (Over.mk (𝟙 V))) (Finsupp.single m 1))
        (PreservesCokernel.π_iso_hom (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))) dV)
      rw [PresheafOfModules.comp_app, ModuleCat.comp_apply] at h
      exact h
    have hiso2S : (PreservesCokernel.iso
          (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS)
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV)).hom.app (op (Over.mk (𝟙 V)))
        (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
            (cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV))).app
          (op (Over.mk (𝟙 V)))
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))))).app (op (Over.mk (𝟙 V)))
            (Finsupp.single m 1))) =
        (cokernel.π ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV))).app (op (Over.mk (𝟙 V)))
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))))).app (op (Over.mk (𝟙 V)))
            (Finsupp.single m 1)) := by
      have h := congrArg (fun (k : (PresheafOfModules.pullback (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).obj
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V)))) ⟶
            cokernel ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV))) =>
          k.app (op (Over.mk (𝟙 V)))
            (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
                (R := (R.over V).obj) φS).unit.app
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))))).app (op (Over.mk (𝟙 V)))
              (Finsupp.single m 1)))
        (PreservesCokernel.π_iso_hom
          (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS)
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV))
      rw [PresheafOfModules.comp_app, ModuleCat.comp_apply] at h
      exact h
    have hiso3S : (HasColimit.isoOfNatIso (parallelPairIsoMk τKS τIS h1S (by simp) :
          parallelPair ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV)) 0 ≅ parallelPair FMS 0)).hom.app
          (op (Over.mk (𝟙 V)))
        ((cokernel.π ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV))).app (op (Over.mk (𝟙 V)))
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))))).app (op (Over.mk (𝟙 V)))
            (Finsupp.single m 1))) =
        (cokernel.π FMS).app (op (Over.mk (𝟙 V))) (τIS.hom.app (op (Over.mk (𝟙 V)))
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))))).app (op (Over.mk (𝟙 V)))
            (Finsupp.single m 1))) := by
      have h := congrArg (fun (k : (PresheafOfModules.pullback (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).obj
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V)))) ⟶
            cokernel FMS) =>
          k.app (op (Over.mk (𝟙 V)))
            (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
                (R := (R.over V).obj) φS).unit.app
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))))).app (op (Over.mk (𝟙 V)))
              (Finsupp.single m 1)))
        (HasColimit.ι_isoOfNatIso_hom (parallelPairIsoMk τKS τIS h1S (by simp) :
            parallelPair ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV)) 0 ≅ parallelPair FMS 0)
          WalkingParallelPair.one)
      simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply,
        parallelPairIsoMk_hom_app] at h
      exact h
    have hτIS : τIS.hom.app (op (Over.mk (𝟙 V)))
        (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
            (R := (R.over V).obj) φS).unit.app
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V))))).app (op (Over.mk (𝟙 V)))
          (Finsupp.single m 1)) =
        Finsupp.single m 1 := by
      simp only [hτISdef, Iso.trans_hom, Functor.mapIso_hom, PresheafOfModules.comp_app,
        ModuleCat.comp_apply]
      rw [unit_pullback_map_app φS isoConstIVS.hom, isoConstIVS_hom_app, genS,
        Finsupp.mapRange_single, map_one]
    have hS : isoPresS.hom.app (op (Over.mk (𝟙 V)))
        (σ'ext (cokernel.π dV (Finsupp.single m 1))) =
        (cokernel.π FMS).app (op (Over.mk (𝟙 V))) (Finsupp.single m 1) := by
      have s1 : σ'ext (cokernel.π dV (Finsupp.single m 1)) =
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj (cokernel dV))).app (op (Over.mk (𝟙 V)))
            (cokernel.π dV (Finsupp.single m 1))) := hσext_eq _
      simp only [hisoPresSdef, Iso.trans_hom, Functor.mapIso_hom,
        PresheafOfModules.comp_app, ModuleCat.comp_apply]
      rw [s1, unit_pullback_map_app φS (PreservesCokernel.iso
          (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))) dV).hom, hiso1S,
        ← unit_pullback_map_app φS (cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map dV)),
        hiso2S, hiso3S, hτIS]
    have hiso1C : (PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) dT).hom.app
          (op V) (cokernel.π dT (Finsupp.single m 1)) =
        (cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)).app (op V)
          (Finsupp.single m 1) := by
      have h := congrArg (fun (k : (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))) ⟶
          cokernel ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)) =>
        k.app (op V) (Finsupp.single m 1))
        (PreservesCokernel.π_iso_hom (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) dT)
      rw [PresheafOfModules.comp_app, ModuleCat.comp_apply] at h
      exact h
    have hg0C : (((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).mapIso eMC).symm.hom ≫
          (PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) dT).hom).app (op V) m =
        (cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)).app (op V)
          (Finsupp.single m 1) := by
      rw [PresheafOfModules.comp_app, ModuleCat.comp_apply]
      have h1 : ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).mapIso eMC).symm.hom.app (op V) m =
          eMC.inv m := rfl
      rw [h1, eMCinv_gen, hiso1C]
    have hiso2C : (PreservesCokernel.iso
          (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC)
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)).hom.app (op V)
        (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
            (cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).app (op V)
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
            (Finsupp.single m 1))) =
        (cokernel.π ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).app (op V)
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
            (Finsupp.single m 1)) := by
      have h := congrArg (fun (k : (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T)))) ⟶
            cokernel ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))) =>
          k.app (op V)
            (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
              (Finsupp.single m 1)))
        (PreservesCokernel.π_iso_hom
          (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC)
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))
      rw [PresheafOfModules.comp_app, ModuleCat.comp_apply] at h
      exact h
    have hiso3C : (PreservesCokernel.iso ((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj)
          ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).hom.app (op (Over.mk (𝟙 V)))
        ((cokernel.π ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).app (op V)
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
            (Finsupp.single m 1))) =
        (cokernel.π (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)))).app (op (Over.mk (𝟙 V)))
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
            (Finsupp.single m 1)) := by
      have h := congrArg (fun (k : ((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj
              ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
                ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))) ⟶
            cokernel (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)))) =>
          k.app (op (Over.mk (𝟙 V)))
            (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
              (Finsupp.single m 1)))
        (PreservesCokernel.π_iso_hom ((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj)
          ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)))
      rw [PresheafOfModules.comp_app, ModuleCat.comp_apply] at h
      exact h
    have hiso4C : (HasColimit.isoOfNatIso (parallelPairIsoMk isoResK2 isoResI2 h1C (by simp) :
          parallelPair (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))) 0 ≅ parallelPair FMS 0)).hom.app
          (op (Over.mk (𝟙 V)))
        ((cokernel.π (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)))).app (op (Over.mk (𝟙 V)))
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
            (Finsupp.single m 1))) =
        (cokernel.π FMS).app (op (Over.mk (𝟙 V))) (isoResI2.hom.app (op (Over.mk (𝟙 V)))
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
            ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
            (Finsupp.single m 1))) := by
      have h := congrArg (fun (k : ((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj
              ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
                ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))) ⟶
            cokernel FMS) =>
          k.app (op (Over.mk (𝟙 V)))
            (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
              (Finsupp.single m 1)))
        (HasColimit.ι_isoOfNatIso_hom (parallelPairIsoMk isoResK2 isoResI2 h1C (by simp) :
            parallelPair (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))) 0 ≅ parallelPair FMS 0)
          WalkingParallelPair.one)
      simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply,
        parallelPairIsoMk_hom_app] at h
      exact h
    have hResPapp : ∀ {P Q : PresheafOfModules.{v} R.obj} (g : P ⟶ Q)
        (x : P.obj (op V)), (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map g).app (op (Over.mk (𝟙 V))) x = g.app (op V) x := by
      intro P Q g x
      rfl
    have hτC : isoResI2.hom.app (op (Over.mk (𝟙 V)))
        (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
          (Finsupp.single m 1)) =
        Finsupp.single m 1 := by
      simp only [hisoResI2def, Iso.trans_hom, Functor.mapIso_hom, PresheafOfModules.comp_app,
        ModuleCat.comp_apply, Functor.map_comp, hResPdef, hResPapp,
        PresheafOfModules.pushforward_map_app_apply,
        isoResI_hom_app]
      simp only [hτICdef, Iso.trans_hom, Functor.mapIso_hom, PresheafOfModules.comp_app,
        ModuleCat.comp_apply, Functor.map_comp]
      rw [unit_pullback_map_app φC isoConstITC.hom, isoConstITC_hom_app, genC,
        Finsupp.mapRange_single, map_one]
    have hinner : ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
          (((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).mapIso eMC).symm.hom ≫
            (PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) dT).hom)).app
          (op V) (unitC.app (op V) m) =
        ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
          (cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).app (op V)
          ((((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
            (Finsupp.single m 1))) := by
      calc ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
              (((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).mapIso eMC).symm.hom ≫
                (PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) dT).hom)).app
            (op V) (unitC.app (op V) m)
          = (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
              (cokernel ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).app (op V)
            ((((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).mapIso eMC).symm.hom ≫
              (PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) dT).hom).app
              (op V) m)) := by
            rw [hunitCdef]
            exact unit_pullback_map_app φC
              (((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).mapIso eMC).symm.hom ≫
                (PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) dT).hom) V m
        _ = (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
              (cokernel ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).app (op V)
            ((cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)).app (op V)
              (Finsupp.single m 1))) :=
          congrArg (fun y => (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C)
              φC).unit.app
              (cokernel ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).app (op V) y)) hg0C
        _ = ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
              (cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).app (op V)
            ((((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
                ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T))))).app (op V)
              (Finsupp.single m 1))) :=
          (unit_pullback_map_app φC
            (cokernel.π ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)) V
            (Finsupp.single m 1)).symm
    have hC : isoPresC.hom.app (op (Over.mk (𝟙 V))) (unitC.app (op V) m) =
        (cokernel.π FMS).app (op (Over.mk (𝟙 V))) (Finsupp.single m 1) := by
      simp only [hisoPresCdef, Iso.trans_hom, PresheafOfModules.comp_app, ModuleCat.comp_apply]
      change (HasColimit.isoOfNatIso (parallelPairIsoMk isoResK2 isoResI2 h1C (by simp) :
            parallelPair (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
              ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))) 0 ≅
            parallelPair FMS 0)).hom.app (op (Over.mk (𝟙 V)))
          ((PreservesCokernel.iso ((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj)
              ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
                ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT))).hom.app
              (op (Over.mk (𝟙 V)))
            ((PreservesCokernel.iso (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC)
                ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).map dT)).hom.app (op V)
              (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
                  (((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).mapIso eMC).symm.hom ≫
                    (PreservesCokernel.iso (PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) dT).hom)).app
                (op V) (unitC.app (op V) m)))) =
        (cokernel.π FMS).app (op (Over.mk (𝟙 V))) (Finsupp.single m 1)
      rw [hinner, hiso2C, hiso3C, hiso4C, hτC]
    rw [hS, hC]
  exact hpres₀

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_hstep12_aux
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (MV : ModuleCat.{v} (R.obj.obj (op V)))
    (extendM : ModuleCat.{v} (R.obj.obj (op V)))
    (φS : (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)) ⟶ (R.over V).obj)
    (PC : PresheafOfModules.{v} R.obj)
    
    (σ'MV : MV ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj MV)).obj (op (Over.mk (𝟙 V))))
    (σ'ext : extendM ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
      ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj extendM)).obj (op (Over.mk (𝟙 V))))
    (θinv : MV ⟶ extendM)
    (uExtIso : extendM ≅ PC.obj (op V))
    (ePb : ((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC ≅ (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
      ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj extendM))
    (huExtIsohom : uExtIso.hom = σ'ext ≫ ePb.inv.app (op (Over.mk (𝟙 V))))
    (e2 : (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC) ≅
      (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj
        ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj extendM)))
    (e3 : (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj
        ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj extendM)) ≅
      (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj
        ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj MV)))
    (he3inv : (e3.inv).val.app (op (Over.mk (𝟙 V))) =
      ((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map
        ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
          ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map θinv))).val.app (op (Over.mk (𝟙 V))))
    (he2inv : (e2.inv).val.app (op (Over.mk (𝟙 V))) =
      ((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map
        ePb.inv).val.app (op (Over.mk (𝟙 V))))
    (hBapp : ∀ {P Q : PresheafOfModules.{v} (R.over V).obj} (f : P ⟶ Q),
      (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) P.presheaf)).app (op (Over.mk (𝟙 V))) ≫
          ((PresheafOfModules.sheafification (R := R.over V)
            (𝟙 (R.over V).obj)).map f).val.app (op (Over.mk (𝟙 V))) =
        f.app (op (Over.mk (𝟙 V))) ≫
          (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) Q.presheaf)).app (op (Over.mk (𝟙 V))))
    (hA : σ'MV ≫ (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
        ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map θinv)).app (op (Over.mk (𝟙 V)))) =
      θinv ≫ σ'ext) :
    (σ'MV ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj MV)).presheaf)).app
        (op (Over.mk (𝟙 V)))) ≫ ((e3.inv ≫ e2.inv).val.app (op (Over.mk (𝟙 V)))) =
      (θinv ≫ uExtIso.hom) ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).presheaf)).app
        (op (Over.mk (𝟙 V))) := by
  have hstep12₀ : (σ'MV ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj MV)).presheaf)).app
        (op (Over.mk (𝟙 V)))) ≫ ((e3.inv ≫ e2.inv).val.app (op (Over.mk (𝟙 V)))) =
      (θinv ≫ uExtIso.hom) ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).presheaf)).app
        (op (Over.mk (𝟙 V))) := by
    have hBappx : ∀ {P Q : PresheafOfModules.{v} (R.over V).obj} (f : P ⟶ Q)
        (x : P.obj (op (Over.mk (𝟙 V)))),
        ((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map f).val.app
            (op (Over.mk (𝟙 V)))
          ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) P.presheaf)).app (op (Over.mk (𝟙 V))) x) =
          (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) Q.presheaf)).app (op (Over.mk (𝟙 V)))
            (f.app (op (Over.mk (𝟙 V))) x) := by
      intro P Q f x
      exact congrArg (fun k => k x) (hBapp f)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    calc (((σ'MV ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
              (CategoryTheory.toSheafify (J.over V) ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj MV)).presheaf)).app (op (Over.mk (𝟙 V)))) ≫
            ((e3.inv ≫ e2.inv).val.app (op (Over.mk (𝟙 V)))))) x
        = (e2.inv).val.app (op (Over.mk (𝟙 V)))
            ((e3.inv).val.app (op (Over.mk (𝟙 V)))
              ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
                (CategoryTheory.toSheafify (J.over V) ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj MV)).presheaf)).app (op (Over.mk (𝟙 V)))
                (σ'MV x))) := rfl
      _ = (e2.inv).val.app (op (Over.mk (𝟙 V)))
            ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
              (CategoryTheory.toSheafify (J.over V)
                ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
                  ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj extendM)).presheaf)).app
              (op (Over.mk (𝟙 V)))
              ((((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
                ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map θinv)).app (op (Over.mk (𝟙 V))))
                (σ'MV x))) :=
          congrArg ((e2.inv).val.app (op (Over.mk (𝟙 V))))
            ((congrArg (fun k => k ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
                (CategoryTheory.toSheafify (J.over V) ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj MV)).presheaf)).app
                (op (Over.mk (𝟙 V))) (σ'MV x))) he3inv).trans
              (hBappx (P := ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj MV))) _ (σ'MV x)))
      _ = (e2.inv).val.app (op (Over.mk (𝟙 V)))
            ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
              (CategoryTheory.toSheafify (J.over V)
                ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
                  ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj extendM)).presheaf)).app
              (op (Over.mk (𝟙 V))) (σ'ext (θinv x))) :=
          congrArg ((e2.inv).val.app (op (Over.mk (𝟙 V))))
            (congrArg _ (congrArg (fun k => k x) hA))
      _ = (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).presheaf)).app
            (op (Over.mk (𝟙 V))) (uExtIso.hom (θinv x)) :=
          (congrArg (fun k => k ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
              (CategoryTheory.toSheafify (J.over V)
                ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
                  ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj extendM)).presheaf)).app
              (op (Over.mk (𝟙 V))) (σ'ext (θinv x)))) he2inv).trans
            ((hBappx ePb.inv (σ'ext (θinv x))).trans
              (congrArg ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
                  (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).presheaf)).app
                  (op (Over.mk (𝟙 V))))
                (congrArg (fun k => k (θinv x)) huExtIsohom).symm))
  exact hstep12₀

set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_counitUnit_aux {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} (S : Sheaf J RingCat.{v})
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (G : SheafOfModules.{v} S) {P : PresheafOfModules.{v} S.obj} (f : P ⟶ G.val)
    {X : C} (x : P.obj (op X)) :
    ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit.app G).val.app (op X)
        (((PresheafOfModules.sheafification (R := S) (𝟙 S.obj)).map f).val.app (op X)
          ((PresheafOfModules.toSheafify (𝟙 S.obj)
            (CategoryTheory.toSheafify J P.presheaf)).app (op X) x)) =
      f.app (op X) x := by
  have hnat := congrArg (fun k => k.app (op X) x) (existsRestrict_sheafifyUnitNaturality S f)
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply] at hnat
  calc ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit.app G).val.app (op X)
        (((PresheafOfModules.sheafification (R := S) (𝟙 S.obj)).map f).val.app (op X)
          ((PresheafOfModules.toSheafify (𝟙 S.obj)
            (CategoryTheory.toSheafify J P.presheaf)).app (op X) x))
      = ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit.app G).val.app (op X)
          ((PresheafOfModules.toSheafify (𝟙 S.obj)
            (CategoryTheory.toSheafify J G.val.presheaf)).app (op X) (f.app (op X) x)) :=
        congrArg (fun k => ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit.app
          G).val.app (op X) k) hnat
    _ = f.app (op X) x := existsRestrict_sheafifyTriangle S G (f.app (op X) x)

set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_hmid_aux {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v})
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (F : SheafOfModules.{v} R)
    (PC : PresheafOfModules.{v} R.obj)
    (e1 : ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj PC).over V ≅
      (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj
        ((PresheafOfModules.pushforward (F := Over.forget V)
          (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv).obj PC))
    (he1inv : e1.inv =
      (TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over V) (K := J)
        (Over.forget V) R PC).inv)
    (εP : PC ⟶ F.val)
    (δ : (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj PC ⟶ F)
    (hδ : ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv PC F).symm εP = δ)
    (x : (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).obj (op (Over.mk (𝟙 V)))) :
    ((SheafOfModules.overFunctor R V).map δ).val.app (op (Over.mk (𝟙 V)))
          ((e1.inv).val.app (op (Over.mk (𝟙 V))) ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).presheaf)).app (op (Over.mk (𝟙 V))) x)) =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (R.over V).obj)).counit.app
            ((SheafOfModules.pushforward (J := J.over V) (K := J) (F := Over.forget V)
              (𝟙 _)).obj F)).val.app (op (Over.mk (𝟙 V)))
          (((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map
            (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map εP)).val.app (op (Over.mk (𝟙 V))) ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).presheaf)).app (op (Over.mk (𝟙 V))) x)) := by
  have hkey := TauCeti.SheafOfModules.sheafification_map_pushforward_map_comp_counit
    (J := J.over V) (K := J) (Over.forget V) R εP
  rw [hδ] at hkey
  have h := (congrArg (fun k => k.val.app (op (Over.mk (𝟙 V))) ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).presheaf)).app (op (Over.mk (𝟙 V))) x)) hkey).symm
  rw [← he1inv] at h
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_hstep3_aux
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (F : SheafOfModules.{v} R)
    (εP : ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T)))) ⟶ F.val)
    (hεPdef : εP = PresheafOfModules.toSheafify (𝟙 R.obj)
      (CategoryTheory.toSheafify J ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T)))).presheaf) ≫
      ((associatedSheafAdjunction R hT).counit.app F).val) :
    (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V)
          (((PresheafOfModules.pushforward (F := Over.forget V)
            (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) :
            PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T))))).presheaf)).app
        (op (Over.mk (𝟙 V))) ≫
        ((TauCeti.SheafOfModules.overSheafificationIso R ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T)))) V).inv.val.app (op (Over.mk (𝟙 V))) ≫
          ((SheafOfModules.overFunctor R V).map
            ((associatedSheafAdjunction R hT).counit.app F)).val.app
            (op (Over.mk (𝟙 V)))) = εP.app (op V) := by
  set e1 := TauCeti.SheafOfModules.overSheafificationIso R ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T)))) V with he1def
  have hεsymm : ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T)))) F).symm
        εP = (associatedSheafAdjunction R hT).counit.app F := by
    rw [Equiv.symm_apply_eq]
    apply (PresheafOfModules.toPresheaf R.obj).map_injective
    simp only [hεPdef, Functor.map_comp, PresheafOfModules.toPresheaf_map_toSheafify,
      PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
      PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def]
  have he1inv : e1.inv =
      (TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over V) (K := J)
        (Over.forget V) R ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T))))).inv := by
    rw [he1def, TauCeti.SheafOfModules.overSheafificationIso_inv,
      TauCeti.SheafOfModules.pushforwardSheafificationIso_inv]
    rfl
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  calc (((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
              (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T))))).presheaf)).app
            (op (Over.mk (𝟙 V))) ≫
          ((e1.inv).val.app (op (Over.mk (𝟙 V))) ≫
            ((SheafOfModules.overFunctor R V).map
              ((associatedSheafAdjunction R hT).counit.app F)).val.app
              (op (Over.mk (𝟙 V)))))) x
      = ((SheafOfModules.overFunctor R V).map
            ((associatedSheafAdjunction R hT).counit.app F)).val.app (op (Over.mk (𝟙 V)))
          ((e1.inv).val.app (op (Over.mk (𝟙 V))) ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T))))).presheaf)).app (op (Over.mk (𝟙 V))) x)) := rfl
    _ = ((PresheafOfModules.sheafificationAdjunction (𝟙 (R.over V).obj)).counit.app
            ((SheafOfModules.pushforward (J := J.over V) (K := J) (F := Over.forget V)
              (𝟙 _)).obj F)).val.app (op (Over.mk (𝟙 V)))
          ((((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map
            (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map εP)).val.app (op (Over.mk (𝟙 V)))) ((PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T))))).presheaf)).app (op (Over.mk (𝟙 V))) x)) :=
        existsRestrict_hmid_aux R V F ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))) : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))).obj (F.val.obj (op T)))) e1 he1inv εP
          ((associatedSheafAdjunction R hT).counit.app F) hεsymm x
    _ = (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map εP).app (op (Over.mk (𝟙 V))) x :=
        existsRestrict_counitUnit_aux (R.over V)
          ((SheafOfModules.pushforward (J := J.over V) (K := J) (F := Over.forget V)
            (𝟙 _)).obj F) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).map εP) x
    _ = εP.app (op V) x := rfl


set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_hA_aux {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (MV : ModuleCat.{v} (R.obj.obj (op V)))
    (extendM : ModuleCat.{v} (R.obj.obj (op V)))
    (θinv : MV ⟶ extendM)
    (σ'MV : MV ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV)).obj (op (Over.mk (𝟙 V))))
    (σ'ext : extendM ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)).obj (op (Over.mk (𝟙 V))))
    (hσ'MVdef' : σ'MV = ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV)).app (op (Over.mk (𝟙 V))) ≫ (ModuleCat.restrictScalarsId' (((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj).app (op (Over.mk (𝟙 V)))).hom (by
          rw [constantPresheafAdj_counit_app_app,
            show Over.mkIdTerminal.{v, v}.from (Over.mk (𝟙 V)) = 𝟙 _ from Over.mkIdTerminal.{v, v}.hom_ext _ _, op_id]; simp; rfl)).hom.app _)
    (hσ'ext_eq : ∀ x : extendM, σ'ext x = ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)).app (op (Over.mk (𝟙 V))) x) :
    σ'MV ≫ (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).map ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).map θinv)).app (op (Over.mk (𝟙 V)))) = θinv ≫ σ'ext := by
  set adjS := (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)) with hadjSdef
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.comp_apply]
  calc (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).map ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).map θinv)).app (op (Over.mk (𝟙 V)))) (σ'MV x)
      = (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).map ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).map θinv)).app (op (Over.mk (𝟙 V)))) ((((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV)).app (op (Over.mk (𝟙 V))) ≫ (ModuleCat.restrictScalarsId' (((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj).app (op (Over.mk (𝟙 V)))).hom (by
          rw [constantPresheafAdj_counit_app_app,
            show Over.mkIdTerminal.{v, v}.from (Over.mk (𝟙 V)) = 𝟙 _ from Over.mkIdTerminal.{v, v}.hom_ext _ _, op_id]; simp; rfl)).hom.app _) x) :=
        congrArg (fun k => (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).map ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).map θinv)).app (op (Over.mk (𝟙 V)))) (k x)) hσ'MVdef'
    _ = ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)).app (op (Over.mk (𝟙 V))) (θinv x) :=
        (congrArg (fun k => k.app (op (Over.mk (𝟙 V))) x)
          (adjS.unit.naturality ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).map θinv))).symm
    _ = σ'ext (θinv x) := (hσ'ext_eq (θinv x)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_mapIsoInv_aux {A B : Type v} [Category A] [Category B]
    (F : A ⥤ B) {P Q : A} (θ : P ≅ Q) :
    (F.mapIso θ).inv = F.map θ.inv := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_mapIsoInv3_aux {A B C D : Type v} [Category A] [Category B]
    [Category C] [Category D] (G : A ⥤ B) (F : B ⥤ C) (H : C ⥤ D) {P Q : A} (θ : P ≅ Q) :
    (H.mapIso (F.mapIso (G.mapIso θ))).inv = H.map (F.map (G.map θ.inv)) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_asIsoTransHom_aux {A : Type v} [Category A] {X Y Z : A}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] [IsIso g] :
    (asIso f ≪≫ asIso g).hom = f ≫ g := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_final_aux
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (F : SheafOfModules.{v} R)
    (extendM : ModuleCat.{v} (R.obj.obj (op V)))
    (PC : PresheafOfModules.{v} R.obj)
    (σ'MV : ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj ((SheafOfModules.overFunctor R V).obj F)) ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj ((SheafOfModules.overFunctor R V).obj F)))).obj (op (Over.mk (𝟙 V))))
    (σ'ext : extendM ⟶ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)).obj (op (Over.mk (𝟙 V))))
    (θ : extendM ≅ ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj ((SheafOfModules.overFunctor R V).obj F)))
    (uExtIso : extendM ≅ PC.obj (op V))
    (ePb : (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC) ≅ ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)))
    (e1 : (SheafOfModules.overFunctor R V).obj ((associatedSheafFunctor R hT).obj (F.val.obj (op T))) ≅ (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC))
    (e2 : (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC) ≅ (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)))
    (e3 : (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj extendM)) ≅ (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj ((SheafOfModules.overFunctor R V).obj F)))))
    (he3inv : (e3.inv).val.app (op (Over.mk (𝟙 V))) =
      ((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).map ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map θ.inv))).val.app (op (Over.mk (𝟙 V))))
    (he2inv : (e2.inv).val.app (op (Over.mk (𝟙 V))) =
      ((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map ePb.inv).val.app (op (Over.mk (𝟙 V))))
    [IsIso σ'ext] [IsIso (ePb.inv.app (op (Over.mk (𝟙 V))))]
    (huExtIsodef : uExtIso = asIso σ'ext ≪≫ asIso (ePb.inv.app (op (Over.mk (𝟙 V)))))
    (hσ'MVdef' : σ'MV = ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj ((SheafOfModules.overFunctor R V).obj F)))).app (op (Over.mk (𝟙 V))) ≫ (ModuleCat.restrictScalarsId' (((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj).app (op (Over.mk (𝟙 V)))).hom (by
          rw [constantPresheafAdj_counit_app_app,
            show Over.mkIdTerminal.{v, v}.from (Over.mk (𝟙 V)) = 𝟙 _ from Over.mkIdTerminal.{v, v}.hom_ext _ _, op_id]; simp; rfl)).hom.app _)
    (hσ'ext_eq : ∀ x : extendM, σ'ext x = ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj extendM)).app (op (Over.mk (𝟙 V))) x)
    (hunitMV : (associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}).unit.app ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V)) =
      σ'MV ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj ((SheafOfModules.overFunctor R V).obj F)))).presheaf)).app (op (Over.mk (𝟙 V))))
    (εP : PC ⟶ F.val)
    (hstep3 : (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).presheaf)).app
        (op (Over.mk (𝟙 V))) ≫
        (e1.inv.val.app (op (Over.mk (𝟙 V))) ≫
          ((SheafOfModules.overFunctor R V).map
            ((associatedSheafAdjunction R hT).counit.app F)).val.app
            (op (Over.mk (𝟙 V)))) = εP.app (op V))
    (hθinvhom : θ.inv ≫ (uExtIso.hom ≫ εP.app (op V)) = 𝟙 ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V))) :
    (associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}).unit.app ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V)) ≫
      (SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).map
        ((e1 ≪≫ e2 ≪≫ e3).inv ≫
          (SheafOfModules.overFunctor R V).map ((associatedSheafAdjunction R hT).counit.app F)) = 𝟙 ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V)) := by
  have hB : ∀ {P Q : PresheafOfModules.{v} (R.over V).obj} (f : P ⟶ Q),
      (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) P.presheaf)) ≫
          ((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map f).val =
        f ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
          (CategoryTheory.toSheafify (J.over V) Q.presheaf)) :=
    fun f => existsRestrict_sheafifyUnitNaturality (R.over V) f
  have hBapp : ∀ {P Q : PresheafOfModules.{v} (R.over V).obj} (f : P ⟶ Q),
      (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) P.presheaf)).app (op (Over.mk (𝟙 V))) ≫
          ((PresheafOfModules.sheafification (R := R.over V)
            (𝟙 (R.over V).obj)).map f).val.app (op (Over.mk (𝟙 V))) =
        f.app (op (Over.mk (𝟙 V))) ≫
          (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
            (CategoryTheory.toSheafify (J.over V) Q.presheaf)).app (op (Over.mk (𝟙 V))) := by
    intro P Q f
    have h := congrArg (fun k => k.app (op (Over.mk (𝟙 V)))) (hB f)
    simpa only [PresheafOfModules.comp_app] using h
  have hA : σ'MV ≫ (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).map
        ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).map θ.inv)).app (op (Over.mk (𝟙 V)))) =
      θ.inv ≫ σ'ext :=
    existsRestrict_hA_aux R hT V ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj ((SheafOfModules.overFunctor R V).obj F)) extendM θ.inv σ'MV σ'ext hσ'MVdef' hσ'ext_eq
  have huExtIsohom : uExtIso.hom = σ'ext ≫ ePb.inv.app (op (Over.mk (𝟙 V))) := by
    rw [huExtIsodef]
    exact existsRestrict_asIsoTransHom_aux σ'ext (ePb.inv.app (op (Over.mk (𝟙 V))))
  have hstep12 : (σ'MV ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk (R.obj.obj (op V)) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))))).obj ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj ((SheafOfModules.overFunctor R V).obj F)))).presheaf)).app
        (op (Over.mk (𝟙 V)))) ≫ ((e3.inv ≫ e2.inv).val.app (op (Over.mk (𝟙 V)))) =
      (θ.inv ≫ uExtIso.hom) ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) (((PresheafOfModules.pushforward (F := Over.forget V) (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv) : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj).obj PC).presheaf)).app
        (op (Over.mk (𝟙 V))) :=
    existsRestrict_hstep12_aux R hT V ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj ((SheafOfModules.overFunctor R V).obj F)) extendM ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj) PC σ'MV σ'ext θ.inv uExtIso ePb huExtIsohom e2 e3 he3inv he2inv hBapp hA
  rw [hunitMV]
  rw [show ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).map
        ((e1 ≪≫ e2 ≪≫ e3).inv ≫ (SheafOfModules.overFunctor R V).map
          ((associatedSheafAdjunction R hT).counit.app F))) =
      ((e3.inv ≫ e2.inv).val.app (op (Over.mk (𝟙 V)))) ≫
        (e1.inv.val.app (op (Over.mk (𝟙 V))) ≫
          ((SheafOfModules.overFunctor R V).map
            ((associatedSheafAdjunction R hT).counit.app F)).val.app
            (op (Over.mk (𝟙 V)))) from by ext x; rfl]
  rw [← Category.assoc, hstep12, Category.assoc (θ.inv ≫ uExtIso.hom), hstep3,
    Category.assoc]
  exact hθinvhom

set_option backward.isDefEq.respectTransparency false in
private theorem existsRestrict_hunitMV_aux {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (MV : ModuleCat.{v} (R.obj.obj (op V)))
    (σ'MV : MV ⟶ (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV))).obj (op (Over.mk (𝟙 V))))
    (hσ'MVdef' : σ'MV = ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).unit.app ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV)).app (op (Over.mk (𝟙 V))) ≫ (ModuleCat.restrictScalarsId' (((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj).app (op (Over.mk (𝟙 V)))).hom (by
          rw [constantPresheafAdj_counit_app_app,
            show Over.mkIdTerminal.{v, v}.from (Over.mk (𝟙 V)) = 𝟙 _ from Over.mkIdTerminal.{v, v}.hom_ext _ _, op_id]; simp; rfl)).hom.app _) :
    (associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}).unit.app MV =
      σ'MV ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) ((constantPresheafAdj RingCat.{v} Over.mkIdTerminal.{v, v}).counit.app (R.over V).obj)).obj ((PresheafOfModules.constFunctor (Cocone.mk ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) (𝟙 ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V)))))) : Cocone ((Functor.const (Over V)ᵒᵖ).obj ((R.over V).obj.obj (op (Over.mk (𝟙 V))))))).obj MV)).presheaf)).app (op (Over.mk (𝟙 V))) := by
  obtain ⟨-, h⟩ := assocSheaf_unit_app_eq_toSheafify (R.over V) Over.mkIdTerminal.{v, v} MV
  rw [hσ'MVdef']
  convert h using 2 <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Suppose `F(V)` is the base change of `F(T)` along `R(T) ⟶ R(V)`, stated by the universal
property. Then there is an isomorphism `β` between the restriction to `C/V` of the associated
sheaf of the `R(T)`-module `F(T)` and the associated sheaf of the sections of `F.over V` at the
terminal object of `C/V`, such that the slice unit followed by the evaluation at the terminal
object of `β.inv` and of the restricted counit is the identity on the section module `F(V)`.

This is the comparison step: the equation at the terminal section module identifies the two maps
out of the slice associated sheaf. -/
theorem exists_restrict_comparison_iso
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (F : SheafOfModules.{v} R)
    (hc : ∀ P : ModuleCat.{v} (R.obj.obj (op V)),
      Function.Bijective (fun g : F.val.obj (op V) ⟶ P =>
        F.val.map (hT.from V).op ≫
          (ModuleCat.restrictScalars (R.obj.map (hT.from V).op).hom).map g)) :
    ∃ β : (SheafOfModules.overFunctor R V).obj
        ((associatedSheafFunctor R hT).obj (F.val.obj (op T))) ≅
        (associatedSheafFunctor (R.over V) Over.mkIdTerminal.{v, v}).obj
          ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V)),
      (associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}).unit.app
          ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V)) ≫
        (SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).map
          (β.inv ≫ (SheafOfModules.overFunctor R V).map ((associatedSheafAdjunction R hT).counit.app F)) =
        𝟙 ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V)) := by
  set M : ModuleCat.{v} (R.obj.obj (op T)) := F.val.obj (op T) with hMdef
  set MV : ModuleCat.{v} (R.obj.obj (op V)) := F.val.obj (op V) with hMVdef
  set φC : (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)) ⟶ R.obj :=
    (constantPresheafAdj RingCat.{v} hT).counit.app R.obj with hφCdef
  set cocC : Cocone ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))) :=
    Cocone.mk (R.obj.obj (op T)) (𝟙 _) with hcocCdef
  set hT' : IsTerminal (Over.mk (𝟙 V)) := Over.mkIdTerminal.{v, v} with hhT'def
  set φS : (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)) ⟶ (R.over V).obj :=
    (constantPresheafAdj RingCat.{v} hT').counit.app (R.over V).obj with hφSdef
  set cocS : Cocone ((Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V))) :=
    Cocone.mk (R.obj.obj (op V)) (𝟙 _) with hcocSdef
  set PC : PresheafOfModules.{v} R.obj :=
    (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
      ((PresheafOfModules.constFunctor cocC).obj M) with hPCdef
  set adjC := PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) (R := R.obj) φC with hadjCdef
  set unitC : (PresheafOfModules.constFunctor cocC).obj M ⟶
      (PresheafOfModules.pushforward (F := 𝟭 C) φC).obj PC :=
    adjC.unit.app ((PresheafOfModules.constFunctor cocC).obj M) with hunitCdef
  set εP : PC ⟶ F.val :=
    PresheafOfModules.toSheafify (𝟙 R.obj) (CategoryTheory.toSheafify J PC.presheaf) ≫
      ((associatedSheafAdjunction R hT).counit.app F).val with hεPdef
  set ρhom : R.obj.obj (op T) →+* R.obj.obj (op V) :=
    (R.obj.map (hT.from V).op).hom with hρdef
  set freeIT : ModuleCat.{v} (R.obj.obj (op T)) :=
    ModuleCat.of (R.obj.obj (op T)) (↥M →₀ R.obj.obj (op T)) with hfreeITdef
  set pT : freeIT ⟶ M :=
    ModuleCat.ofHom (Finsupp.linearCombination (R.obj.obj (op T)) (fun m => m)) with hpTdef
  have hpTepi : Epi pT := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    exact ⟨Finsupp.single m 1, by
      rw [hpTdef]
      change Finsupp.linearCombination (R.obj.obj (op T)) (fun m => m)
        (Finsupp.single m 1) = m
      rw [Finsupp.linearCombination_single]
      simp⟩
  set KT : Type v := {x : ↥freeIT // pT x = 0} with hKTdef
  set freeKT : ModuleCat.{v} (R.obj.obj (op T)) :=
    ModuleCat.of (R.obj.obj (op T)) (KT →₀ R.obj.obj (op T)) with hfreeKTdef
  set KTmod : ModuleCat.{v} (R.obj.obj (op T)) :=
    ModuleCat.of (R.obj.obj (op T)) (LinearMap.ker pT.hom) with hKTmoddef
  set ιT : KTmod ⟶ freeIT :=
    ModuleCat.ofHom (LinearMap.ker pT.hom).subtype with hιTdef
  have hιp : ιT ≫ pT = 0 := by
    ext x
    exact LinearMap.mem_ker.mp x.2
  haveI : Mono ιT := by
    rw [ModuleCat.mono_iff_injective]
    exact Subtype.val_injective
  have hkerlim : IsLimit (KernelFork.ofι ιT hιp) :=
    KernelFork.IsLimit.ofι' ιT hιp (fun {W} k hk => ⟨ModuleCat.ofHom
      (LinearMap.codRestrict (LinearMap.ker pT.hom) k.hom (fun x => by
        rw [LinearMap.mem_ker]
        have h0 := congrArg (fun (f : W ⟶ M) => f x) hk
        simpa [ModuleCat.comp_apply] using h0)), by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl⟩)
  set qT : freeKT ⟶ KTmod :=
    ModuleCat.ofHom (Finsupp.linearCombination (R.obj.obj (op T))
      (fun k => (⟨k.1, LinearMap.mem_ker.mpr k.2⟩ : LinearMap.ker pT.hom))) with hqTdef
  have hqTepi : Epi qT := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    exact ⟨Finsupp.single ⟨y.1, LinearMap.mem_ker.mp y.2⟩ 1, by
      show Finsupp.linearCombination (R.obj.obj (op T))
        (fun k : KT => (⟨k.1, LinearMap.mem_ker.mpr k.2⟩ : LinearMap.ker pT.hom))
        (Finsupp.single (⟨y.1, LinearMap.mem_ker.mp y.2⟩ : KT) 1) = y
      rw [Finsupp.linearCombination_single, one_smul]⟩
  set dT : freeKT ⟶ freeIT := qT ≫ ιT with hdTdef
  have hdTp : dT ≫ pT = 0 := by
    rw [hdTdef, Category.assoc, hιp, comp_zero]
  have hcokT : IsColimit (CokernelCofork.ofπ pT hdTp) := by
    have hcok_ker : IsColimit (CokernelCofork.ofπ pT hιp) :=
      Abelian.epiIsCokernelOfKernel (KernelFork.ofι ιT hιp) hkerlim
    refine CokernelCofork.IsColimit.ofπ' pT hdTp (fun {W} k hk => ?_)
    have hk' : ιT ≫ k = 0 := by
      rw [← cancel_epi qT, comp_zero]
      simpa [hdTdef, Category.assoc] using hk
    exact ⟨hcok_ker.desc (CokernelCofork.ofπ k hk'),
      hcok_ker.fac (CokernelCofork.ofπ k hk') WalkingParallelPair.one⟩
  set eMC : cokernel dT ≅ M :=
    (hcokT.coconePointUniqueUpToIso (colimit.isColimit (parallelPair dT 0))).symm with heMCdef
  have heMCfac : cokernel.π dT ≫ eMC.hom = pT := by
    have h1 : eMC.hom =
        (colimit.isColimit (parallelPair dT 0)).desc (CokernelCofork.ofπ pT hdTp) := by
      rw [heMCdef]
      rfl
    rw [h1]
    exact (colimit.isColimit (parallelPair dT 0)).fac _ WalkingParallelPair.one
  set freeIV : ModuleCat.{v} (R.obj.obj (op V)) :=
    ModuleCat.of (R.obj.obj (op V)) (↥M →₀ R.obj.obj (op V)) with hfreeIVdef
  set freeKV : ModuleCat.{v} (R.obj.obj (op V)) :=
    ModuleCat.of (R.obj.obj (op V)) (KT →₀ R.obj.obj (op V)) with hfreeKVdef
  set dV : freeKV ⟶ freeIV := ModuleCat.ofHom (Finsupp.linearCombination (R.obj.obj (op V)) (fun k => Finsupp.mapRange ρhom (map_zero ρhom)
      (dT (Finsupp.single k 1)))) with hdVdef
  set extendM : ModuleCat.{v} (R.obj.obj (op V)) := cokernel dV with hextendMdef
  set freeObjCM : PresheafOfModules.{v} R.obj :=
    PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj ↥M) with hfreeObjCMdef
  set freeObjCK : PresheafOfModules.{v} R.obj :=
    PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj KT) with hfreeObjCKdef
  set freeObjSM : PresheafOfModules.{v} (R.over V).obj :=
    PresheafOfModules.freeObj (R := (R.over V).obj)
      ((Functor.const (Over V)ᵒᵖ).obj ↥M) with hfreeObjSMdef
  set freeObjSK : PresheafOfModules.{v} (R.over V).obj :=
    PresheafOfModules.freeObj (R := (R.over V).obj)
      ((Functor.const (Over V)ᵒᵖ).obj KT) with hfreeObjSKdef
  set isoConstITC : (PresheafOfModules.constFunctor cocC).obj freeIT ≅
      PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
        ((Functor.const Cᵒᵖ).obj ↥M)  := PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
      intro X Y f
      apply ModuleCat.free_hom_ext
      intro m
      simp only [PresheafOfModules.constFunctor]
      change ModuleCat.freeMk m = _
      exact (ModuleCat.freeDesc_apply (↾fun x => ModuleCat.freeMk x) m).symm) with hisoConstITCdef
  have isoConstITC_hom_app : ∀ (W : Cᵒᵖ)
      (x : ((PresheafOfModules.constFunctor cocC).obj freeIT).obj W),
      isoConstITC.hom.app W x = x := by
    intro W x
    rfl
  have isoConstITC_inv_app : ∀ (W : Cᵒᵖ)
      (x : (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
        ((Functor.const Cᵒᵖ).obj ↥M)).obj W),
      isoConstITC.inv.app W x = x := by
    intro W x
    rfl
  set isoConstKTC : (PresheafOfModules.constFunctor cocC).obj freeKT ≅
      PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
        ((Functor.const Cᵒᵖ).obj KT)  := PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
      intro X Y f
      apply ModuleCat.free_hom_ext
      intro m
      simp only [PresheafOfModules.constFunctor]
      change ModuleCat.freeMk m = _
      exact (ModuleCat.freeDesc_apply (↾fun x => ModuleCat.freeMk x) m).symm) with hisoConstKTCdef
  have isoConstKTC_hom_app : ∀ (W : Cᵒᵖ)
      (x : ((PresheafOfModules.constFunctor cocC).obj freeKT).obj W),
      isoConstKTC.hom.app W x = x := by
    intro W x
    rfl
  have isoConstKTC_inv_app : ∀ (W : Cᵒᵖ)
      (x : (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
        ((Functor.const Cᵒᵖ).obj KT)).obj W),
      isoConstKTC.inv.app W x = x := by
    intro W x
    rfl
  set isoConstIVS : (PresheafOfModules.constFunctor cocS).obj freeIV ≅
      PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
        ((Functor.const (Over V)ᵒᵖ).obj ↥M)  := PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
      intro X Y f
      apply ModuleCat.free_hom_ext
      intro m
      simp only [PresheafOfModules.constFunctor]
      change ModuleCat.freeMk m = _
      exact (ModuleCat.freeDesc_apply (↾fun x => ModuleCat.freeMk x) m).symm) with hisoConstIVSdef
  have isoConstIVS_hom_app : ∀ (W : (Over V)ᵒᵖ)
      (x : ((PresheafOfModules.constFunctor cocS).obj freeIV).obj W),
      isoConstIVS.hom.app W x = x := by
    intro W x
    rfl
  have isoConstIVS_inv_app : ∀ (W : (Over V)ᵒᵖ)
      (x : (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
        ((Functor.const (Over V)ᵒᵖ).obj ↥M)).obj W),
      isoConstIVS.inv.app W x = x := by
    intro W x
    rfl
  set isoConstKVS : (PresheafOfModules.constFunctor cocS).obj freeKV ≅
      PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
        ((Functor.const (Over V)ᵒᵖ).obj KT)  := PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
      intro X Y f
      apply ModuleCat.free_hom_ext
      intro m
      simp only [PresheafOfModules.constFunctor]
      change ModuleCat.freeMk m = _
      exact (ModuleCat.freeDesc_apply (↾fun x => ModuleCat.freeMk x) m).symm) with hisoConstKVSdef
  have isoConstKVS_hom_app : ∀ (W : (Over V)ᵒᵖ)
      (x : ((PresheafOfModules.constFunctor cocS).obj freeKV).obj W),
      isoConstKVS.hom.app W x = x := by
    intro W x
    rfl
  have isoConstKVS_inv_app : ∀ (W : (Over V)ᵒᵖ)
      (x : (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
        ((Functor.const (Over V)ᵒᵖ).obj KT)).obj W),
      isoConstKVS.inv.app W x = x := by
    intro W x
    rfl
  obtain ⟨eIC, heIC⟩ := assocSheaf_pullback_freeObj_iso (C := C) φC
    ((Functor.const Cᵒᵖ).obj ↥M)
  obtain ⟨eKC, heKC⟩ := assocSheaf_pullback_freeObj_iso (C := C) φC
    ((Functor.const Cᵒᵖ).obj KT)
  obtain ⟨eIS, heIS⟩ := assocSheaf_pullback_freeObj_iso (C := Over V) φS
    ((Functor.const (Over V)ᵒᵖ).obj ↥M)
  obtain ⟨eKS, heKS⟩ := assocSheaf_pullback_freeObj_iso (C := Over V) φS
    ((Functor.const (Over V)ᵒᵖ).obj KT)
  set τIS : (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
      ((PresheafOfModules.constFunctor cocS).obj freeIV) ≅ freeObjSM :=
    (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).mapIso isoConstIVS) :
      (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
          ((PresheafOfModules.constFunctor cocS).obj freeIV) ≅
        (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
          (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
            ((Functor.const (Over V)ᵒᵖ).obj ↥M))) ≪≫ eIS with hτISdef

  set τKS : (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
      ((PresheafOfModules.constFunctor cocS).obj freeKV) ≅ freeObjSK :=
    (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).mapIso isoConstKVS) :
      (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
          ((PresheafOfModules.constFunctor cocS).obj freeKV) ≅
        (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
          (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
            ((Functor.const (Over V)ᵒᵖ).obj KT))) ≪≫ eKS with hτKSdef

  set τIC : (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
      ((PresheafOfModules.constFunctor cocC).obj freeIT) ≅ freeObjCM :=
    (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).mapIso isoConstITC) :
      (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
          ((PresheafOfModules.constFunctor cocC).obj freeIT) ≅
        (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
          (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
            ((Functor.const Cᵒᵖ).obj ↥M))) ≪≫ eIC with hτICdef

  set τKC : (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
      ((PresheafOfModules.constFunctor cocC).obj freeKT) ≅ freeObjCK :=
    (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).mapIso isoConstKTC) :
      (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
          ((PresheafOfModules.constFunctor cocC).obj freeKT) ≅
        (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).obj
          (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
            ((Functor.const Cᵒᵖ).obj KT))) ≪≫ eKC with hτKCdef

  have hfreeCM : ∀ {W X : Cᵒᵖ} (f : W ⟶ X) (z : ↥M →₀ R.obj.obj W),
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj ↥M)).map f z =
        Finsupp.mapRange (R.obj.map f).hom (map_zero _) z := by
    intro W X f z
    induction z using Finsupp.induction_linear with
    | zero => exact (map_zero _).trans (Finsupp.mapRange_zero).symm
    | add z₁ z₂ hz₁ hz₂ =>
      exact (map_add _ _ _).trans ((congrArg₂ HAdd.hAdd hz₁ hz₂).trans
        (Finsupp.mapRange_add (fun x y => map_add _ x y) z₁ z₂).symm)
    | single m b =>
      conv_lhs => rw [← Finsupp.smul_single_one]
      change (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj ↥M)).map f
        (b • ModuleCat.freeMk m) = _
      rw [map_smul, TauCeti.PresheafOfModules.freeObj_map_freeMk]
      change ((R.obj.map f).hom b) • (Finsupp.single m 1 : ↥M →₀ R.obj.obj X) =
        Finsupp.mapRange (R.obj.map f).hom (map_zero _) (Finsupp.single m b)
      rw [Finsupp.mapRange_single, Finsupp.smul_single_one]
  have hfreeSM : ∀ {W X : (Over V)ᵒᵖ} (f : W ⟶ X) (z : ↥M →₀ R.obj.obj (op W.unop.left)),
      (PresheafOfModules.freeObj (R := (R.over V).obj)
        ((Functor.const (Over V)ᵒᵖ).obj ↥M)).map f z =
        Finsupp.mapRange ((R.over V).obj.map f).hom (map_zero _) z := by
    intro W X f z
    induction z using Finsupp.induction_linear with
    | zero => exact (map_zero _).trans (Finsupp.mapRange_zero).symm
    | add z₁ z₂ hz₁ hz₂ =>
      exact (map_add _ _ _).trans ((congrArg₂ HAdd.hAdd hz₁ hz₂).trans
        (Finsupp.mapRange_add (fun x y => map_add _ x y) z₁ z₂).symm)
    | single m b =>
      conv_lhs => rw [← Finsupp.smul_single_one]
      change (PresheafOfModules.freeObj (R := (R.over V).obj)
          ((Functor.const (Over V)ᵒᵖ).obj ↥M)).map f
        (b • ModuleCat.freeMk m) = _
      rw [map_smul, TauCeti.PresheafOfModules.freeObj_map_freeMk]
      change (((R.over V).obj.map f).hom b) •
          (Finsupp.single m 1 : ↥M →₀ (R.over V).obj.obj X) =
        Finsupp.mapRange ((R.over V).obj.map f).hom (map_zero _) (Finsupp.single m b)
      rw [Finsupp.mapRange_single, Finsupp.smul_single_one]
  set αC : ((Functor.const Cᵒᵖ).obj KT) ⟶ freeObjCM.presheaf ⋙ forget Ab :=
    { app := fun W => TypeCat.ofHom fun k => Finsupp.mapRange (φC.app W).hom (map_zero _)
        (dT (Finsupp.single k 1))
      naturality := by
        intro W X f
        have hφ : (φC.app X).hom = (R.obj.map f).hom.comp (φC.app W).hom := by
          have h := φC.naturality f
          simp only [Functor.const_obj_map, Category.id_comp] at h
          exact congrArg RingCat.Hom.hom h
        ext k
        change Finsupp.mapRange (φC.app X).hom (map_zero _)
            (dT (Finsupp.single k 1)) =
          freeObjCM.map f (Finsupp.mapRange (φC.app W).hom (map_zero _)
            (dT (Finsupp.single k 1)))
        rw [hfreeCM, Finsupp.mapRange_mapRange]
        simp only [show ⇑(R.obj.map f).hom ∘ ⇑(φC.app W).hom = ⇑(φC.app X).hom from by
          funext x
          exact (DFunLike.congr_fun hφ x).symm] } with hαCdef
  set FMC : freeObjCK ⟶ freeObjCM := PresheafOfModules.freeObjDesc αC with hFMCdef
  have hFMCgen : ∀ (W : Cᵒᵖ) (k : KT),
      FMC.app W (ModuleCat.freeMk k) =
        Finsupp.mapRange (φC.app W).hom (map_zero _) (dT (Finsupp.single k 1)) := by
    intro W k
    rw [hFMCdef, PresheafOfModules.freeObjDesc_app]
    exact ModuleCat.freeDesc_apply _ _
  set αS : ((Functor.const (Over V)ᵒᵖ).obj KT) ⟶ freeObjSM.presheaf ⋙ forget Ab :=
    { app := fun W => TypeCat.ofHom fun k => Finsupp.mapRange (φC.app (op W.unop.left)).hom (map_zero _)
        (dT (Finsupp.single k 1))
      naturality := by
        intro W X f
        have hφ : (φC.app (op X.unop.left)).hom =
            (R.obj.map ((Over.forget V).map f.unop).op).hom.comp
              (φC.app (op W.unop.left)).hom := by
          have h := φC.naturality ((Over.forget V).map f.unop).op
          simp only [Functor.const_obj_map, Category.id_comp] at h
          exact congrArg RingCat.Hom.hom h
        ext k
        change Finsupp.mapRange (φC.app (op X.unop.left)).hom (map_zero _)
            (dT (Finsupp.single k 1)) =
          freeObjSM.map f (Finsupp.mapRange (φC.app (op W.unop.left)).hom (map_zero _)
            (dT (Finsupp.single k 1)))
        rw [hfreeSM, Finsupp.mapRange_mapRange]
        simp only [show ⇑((R.over V).obj.map f).hom ∘
              ⇑(φC.app (op W.unop.left)).hom = ⇑(φC.app (op X.unop.left)).hom from by
            funext x
            show (R.obj.map ((Over.forget V).map f.unop).op).hom
                ((φC.app (op W.unop.left)).hom x) = (φC.app (op X.unop.left)).hom x
            exact (DFunLike.congr_fun hφ x).symm] } with hαSdef
  set FMS : freeObjSK ⟶ freeObjSM := PresheafOfModules.freeObjDesc αS with hFMSdef
  have hFMSgen : ∀ (W : (Over V)ᵒᵖ) (k : KT),
      FMS.app W (ModuleCat.freeMk k) =
        Finsupp.mapRange (φC.app (op W.unop.left)).hom (map_zero _)
          (dT (Finsupp.single k 1)) := by
    intro W k
    rw [hFMSdef, PresheafOfModules.freeObjDesc_app]
    exact ModuleCat.freeDesc_apply _ _
  set ResP : PresheafOfModules.{v} R.obj ⥤ PresheafOfModules.{v} (R.over V).obj :=
    PresheafOfModules.pushforward (F := Over.forget V)
      (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv with hResPdef
  set isoResI : ResP.obj freeObjCM ≅ freeObjSM :=
    PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
      intro X Y f
      apply ModuleCat.free_hom_ext
      intro m
      change ((PresheafOfModules.freeObj (R := R.obj)
            ((Functor.const Cᵒᵖ).obj ↥M)).map ((Over.forget V).map f.unop).op)
          (ModuleCat.freeMk m) =
        ((PresheafOfModules.freeObj (R := (R.over V).obj)
            ((Functor.const (Over V)ᵒᵖ).obj ↥M)).map f) (ModuleCat.freeMk m)
      rw [TauCeti.PresheafOfModules.freeObj_map_freeMk,
        TauCeti.PresheafOfModules.freeObj_map_freeMk]
      simp) with hisoResIdef
  have isoResI_hom_app : ∀ (W : (Over V)ᵒᵖ) (x : (ResP.obj freeObjCM).obj W),
      isoResI.hom.app W x = x := by
    intro W x
    rfl
  have isoResI_inv_app : ∀ (W : (Over V)ᵒᵖ) (x : freeObjSM.obj W),
      isoResI.inv.app W x = x := by
    intro W x
    rfl
  set isoResK : ResP.obj freeObjCK ≅ freeObjSK :=
    PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
      intro X Y f
      apply ModuleCat.free_hom_ext
      intro m
      change ((PresheafOfModules.freeObj (R := R.obj)
            ((Functor.const Cᵒᵖ).obj KT)).map ((Over.forget V).map f.unop).op)
          (ModuleCat.freeMk m) =
        ((PresheafOfModules.freeObj (R := (R.over V).obj)
            ((Functor.const (Over V)ᵒᵖ).obj KT)).map f) (ModuleCat.freeMk m)
      rw [TauCeti.PresheafOfModules.freeObj_map_freeMk,
        TauCeti.PresheafOfModules.freeObj_map_freeMk]
      simp) with hisoResKdef
  have isoResK_hom_app : ∀ (W : (Over V)ᵒᵖ) (x : (ResP.obj freeObjCK).obj W),
      isoResK.hom.app W x = x := by
    intro W x
    rfl
  have isoResK_inv_app : ∀ (W : (Over V)ᵒᵖ) (x : freeObjSK.obj W),
      isoResK.inv.app W x = x := by
    intro W x
    rfl
  set isoResI2 := ResP.mapIso τIC ≪≫ isoResI with hisoResI2def
  set isoResK2 := ResP.mapIso τKC ≪≫ isoResK with hisoResK2def
  have unit_pullback_map_app : ∀ {D : Type v} [SmallCategory D]
      {S₀ R₀ : Dᵒᵖ ⥤ RingCat.{v}} (φ : S₀ ⟶ R₀) {P Q : PresheafOfModules.{v} S₀}
      (g : P ⟶ Q) (X : D) (x : P.obj (op X)),
      ((PresheafOfModules.pullback (F := 𝟭 D) φ).map g).app (op X)
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 D) φ).unit.app P).app
            (op X) x) =
        (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 D) φ).unit.app Q).app
            (op X)) (g.app (op X) x) := by
    intro D _ S₀ R₀ φ P Q g X x
    have h := congrArg (fun (k' : P ⟶ (PresheafOfModules.pushforward (F := 𝟭 D) φ).obj
        ((PresheafOfModules.pullback (F := 𝟭 D) φ).obj Q)) => k'.app (op X) x)
      ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 D) φ).unit.naturality g)
    rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app, ModuleCat.comp_apply,
      ModuleCat.comp_apply] at h
    exact h.symm
  have genC : ∀ (X : C) (y : ↥M →₀ R.obj.obj (op T)),
      eIC.hom.app (op X)
        (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
          (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
            ((Functor.const Cᵒᵖ).obj ↥M))).app (op X) y) =
        Finsupp.mapRange (φC.app (op X)).hom (map_zero _) y := by
    intro X y
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, Finsupp.mapRange_zero]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, map_add, hy₁, hy₂]
      exact (Finsupp.mapRange_add (fun x y => map_add _ x y) y₁ y₂).symm
    | single m b =>
      conv_lhs => rw [show Finsupp.single m b =
          b • (ModuleCat.freeMk m : ↥M →₀ R.obj.obj (op T)) from
        (Finsupp.smul_single_one m b).symm]
      rw [map_smul, Finsupp.mapRange_single, ← Finsupp.smul_single_one]
      have h2 : eIC.hom.app (op X)
          (b • (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
            (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
              ((Functor.const Cᵒᵖ).obj ↥M))).app (op X) (ModuleCat.freeMk m))) =
          (φC.app (op X)).hom b • eIC.hom.app (op X)
            (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
              (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
                ((Functor.const Cᵒᵖ).obj ↥M))).app (op X) (ModuleCat.freeMk m)) := by
        have h3 := map_smul ((ModuleCat.restrictScalars (φC.app (op X)).hom).map
          (eIC.hom.app (op X))).hom b
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
            (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
              ((Functor.const Cᵒᵖ).obj ↥M))).app (op X) (ModuleCat.freeMk m))
        exact h3
      rw [h2]
      exact congrArg ((φC.app (op X)).hom b • ·) (heIC X m)
  have genS : ∀ (X : Over V) (y : ↥M →₀ R.obj.obj (op V)),
      eIS.hom.app (op X)
        (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
            (R := (R.over V).obj) φS).unit.app
          (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
            ((Functor.const (Over V)ᵒᵖ).obj ↥M))).app (op X) y) =
        Finsupp.mapRange (φS.app (op X)).hom (map_zero _) y := by
    intro X y
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, Finsupp.mapRange_zero]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, map_add, hy₁, hy₂]
      exact (Finsupp.mapRange_add (fun x y => map_add _ x y) y₁ y₂).symm
    | single m b =>
      conv_lhs => rw [show Finsupp.single m b =
          b • (ModuleCat.freeMk m : ↥M →₀ R.obj.obj (op V)) from
        (Finsupp.smul_single_one m b).symm]
      rw [map_smul, Finsupp.mapRange_single, ← Finsupp.smul_single_one]
      have h2 : eIS.hom.app (op X)
          (b • (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).unit.app
            (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
              ((Functor.const (Over V)ᵒᵖ).obj ↥M))).app (op X) (ModuleCat.freeMk m))) =
          (φS.app (op X)).hom b • eIS.hom.app (op X)
            (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
                (R := (R.over V).obj) φS).unit.app
              (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
                ((Functor.const (Over V)ᵒᵖ).obj ↥M))).app (op X) (ModuleCat.freeMk m)) := by
        have h3 := map_smul ((ModuleCat.restrictScalars (φS.app (op X)).hom).map
          (eIS.hom.app (op X))).hom b
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
              (R := (R.over V).obj) φS).unit.app
            (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
              ((Functor.const (Over V)ᵒᵖ).obj ↥M))).app (op X) (ModuleCat.freeMk m))
        exact h3
      rw [h2]
      exact congrArg ((φS.app (op X)).hom b • ·) (heIS X m)
  have eKCinv : ∀ (X : C) (k : KT),
      eKC.inv.app (op X) (ModuleCat.freeMk k) =
        (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
          (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
            ((Functor.const Cᵒᵖ).obj KT))).app (op X) (ModuleCat.freeMk k)) := by
    intro X k
    have hinv : eKC.hom.app (op X) (eKC.inv.app (op X) (ModuleCat.freeMk k)) =
        ModuleCat.freeMk k := by
      have h := congrArg (fun (k' : freeObjCK ⟶ freeObjCK) =>
        k'.app (op X) (ModuleCat.freeMk k)) (Iso.inv_hom_id eKC)
      rw [PresheafOfModules.comp_app, ModuleCat.comp_apply] at h
      exact h
    have hunit : eKC.hom.app (op X)
        (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φC).unit.app
          (PresheafOfModules.freeObj (R := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))
            ((Functor.const Cᵒᵖ).obj KT))).app (op X) (ModuleCat.freeMk k)) =
        ModuleCat.freeMk k := heKC X k
    have hinj : Function.Injective (eKC.hom.app (op X)) := by
      intro a b hab
      have h := congrArg (eKC.inv.app (op X)) hab
      simpa [← ModuleCat.comp_apply, ← PresheafOfModules.comp_app, Iso.hom_inv_id eKC] using h
    exact hinj (hinv.trans hunit.symm)
  have eKSinv : ∀ (X : Over V) (k : KT),
      eKS.inv.app (op X) (ModuleCat.freeMk k) =
        (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
            (R := (R.over V).obj) φS).unit.app
          (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
            ((Functor.const (Over V)ᵒᵖ).obj KT))).app (op X) (ModuleCat.freeMk k)) := by
    intro X k
    have hinv : eKS.hom.app (op X) (eKS.inv.app (op X) (ModuleCat.freeMk k)) =
        ModuleCat.freeMk k := by
      have h := congrArg (fun (k' : freeObjSK ⟶ freeObjSK) =>
        k'.app (op X) (ModuleCat.freeMk k)) (Iso.inv_hom_id eKS)
      rw [PresheafOfModules.comp_app, ModuleCat.comp_apply] at h
      exact h
    have hunit : eKS.hom.app (op X)
        (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V))
            (R := (R.over V).obj) φS).unit.app
          (PresheafOfModules.freeObj (R := (Functor.const (Over V)ᵒᵖ).obj (R.obj.obj (op V)))
            ((Functor.const (Over V)ᵒᵖ).obj KT))).app (op X) (ModuleCat.freeMk k)) =
        ModuleCat.freeMk k := heKS X k
    have hinj : Function.Injective (eKS.hom.app (op X)) := by
      intro a b hab
      have h := congrArg (eKS.inv.app (op X)) hab
      simpa [← ModuleCat.comp_apply, ← PresheafOfModules.comp_app, Iso.hom_inv_id eKS] using h
    exact hinj (hinv.trans hunit.symm)
  have hm₁appC : ∀ (X : C) (k : KT),
      ((PresheafOfModules.constFunctor cocC).map dT).app (op X) (ModuleCat.freeMk k) =
        dT (Finsupp.single k 1) := by
    intro X k
    simp only [PresheafOfModules.constFunctor]
    exact rfl
  have hm₁appS : ∀ (W : (Over V)ᵒᵖ) (k : KT),
      ((PresheafOfModules.constFunctor cocS).map dV).app W (ModuleCat.freeMk k) =
        dV (ModuleCat.freeMk k) := by
    intro W k
    simp only [PresheafOfModules.constFunctor]
    exact rfl
  have hdVgen : ∀ k : KT, dV (ModuleCat.freeMk k) =
      Finsupp.mapRange ρhom (map_zero _) (dT (Finsupp.single k 1)) := by
    intro k
    change (Finsupp.linearCombination (R.obj.obj (op V)) (fun k =>
        Finsupp.mapRange ρhom (map_zero _) (dT (Finsupp.single k 1))))
      (Finsupp.single k 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hφSρ : ∀ X : (Over V)ᵒᵖ, ((φS.app X).hom).comp ρhom =
      (φC.app (op X.unop.left)).hom := by
    intro X
    have hleft : (hT'.from X.unop).left = X.unop.hom := by
      have hh : hT'.from X.unop = Over.homMk X.unop.hom (by simp) := hT'.hom_ext _ _
      rw [hh]
      rfl
    have h1 : φS.app X = R.obj.map X.unop.hom.op := by
      rw [hφSdef, constantPresheafAdj_counit_app_app]
      change R.obj.map ((hT'.from X.unop).left).op = R.obj.map X.unop.hom.op
      rw [hleft]
    have hcomp : R.obj.map (hT.from V).op ≫ φS.app X = φC.app (op X.unop.left) := by
      simp only [h1, hφCdef, constantPresheafAdj_counit_app_app, ← R.obj.map_comp,
        ← CategoryTheory.op_comp, Opposite.unop_op,
        hT.hom_ext (X.unop.hom ≫ hT.from V) (hT.from X.unop.left)]
    have h2 := congrArg RingCat.Hom.hom hcomp
    exact h2
  have hφSρ_fun : ∀ X : (Over V)ᵒᵖ, ⇑(φS.app X).hom ∘ ⇑ρhom =
      ⇑(φC.app (op X.unop.left)).hom := by
    intro X
    funext x
    exact DFunLike.congr_fun (hφSρ X) x
  have h1C : ResP.map ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
        ((PresheafOfModules.constFunctor cocC).map dT)) ≫ isoResI2.hom =
      isoResK2.hom ≫ FMS := by
    rw [← cancel_epi isoResK2.inv]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply PresheafOfModules.free_hom_ext
    ext W k
    change eIC.hom.app (op W.unop.left)
        (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map isoConstITC.hom).app
            (op W.unop.left)
          (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
              ((PresheafOfModules.constFunctor cocC).map dT)).app (op W.unop.left)
            (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
                isoConstKTC.inv).app (op W.unop.left)
              (eKC.inv.app (op W.unop.left) (ModuleCat.freeMk k))))) =
      FMS.app W (ModuleCat.freeMk k)
    rw [eKCinv, unit_pullback_map_app φC isoConstKTC.inv, isoConstKTC_inv_app,
      unit_pullback_map_app φC ((PresheafOfModules.constFunctor cocC).map dT), hm₁appC,
      unit_pullback_map_app φC isoConstITC.hom, isoConstITC_hom_app, genC, hFMSgen]
  have h1S : (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
        ((PresheafOfModules.constFunctor cocS).map dV) ≫ τIS.hom =
      τKS.hom ≫ FMS := by
    rw [← cancel_epi τKS.inv]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply PresheafOfModules.free_hom_ext
    ext W k
    change eIS.hom.app W
        (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
            isoConstIVS.hom).app W
          (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
              ((PresheafOfModules.constFunctor cocS).map dV)).app W
            (((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
                isoConstKVS.inv).app W
              (eKS.inv.app W (ModuleCat.freeMk k))))) =
      FMS.app W (ModuleCat.freeMk k)
    rw [eKSinv, unit_pullback_map_app φS isoConstKVS.inv, isoConstKVS_inv_app,
      unit_pullback_map_app φS ((PresheafOfModules.constFunctor cocS).map dV), hm₁appS, hdVgen,
      unit_pullback_map_app φS isoConstIVS.hom, isoConstIVS_hom_app, genS,
      Finsupp.mapRange_mapRange]
    simp only [hφSρ_fun]
    rw [hFMSgen]
  set adjS := PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 (Over V)) (R := (R.over V).obj) φS with hadjSdef
  haveI : PreservesColimitsOfSize.{v, v} (PresheafOfModules.constFunctor cocC) :=
    ⟨fun {_} _ => ⟨fun {_} => ⟨fun {_} hc => ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _
      (fun X => isColimitOfPreserves (ModuleCat.restrictScalars (cocC.ι.app X).hom) hc)⟩⟩⟩⟩
  haveI : PreservesColimitsOfSize.{v, v} (PresheafOfModules.constFunctor cocS) :=
    ⟨fun {_} _ => ⟨fun {_} => ⟨fun {_} hc => ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _
      (fun X => isColimitOfPreserves (ModuleCat.restrictScalars (cocS.ι.app X).hom) hc)⟩⟩⟩⟩
  haveI : PreservesColimitsOfSize.{v, v} (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC) :=
    adjC.leftAdjoint_preservesColimits
  haveI : PreservesColimitsOfSize.{v, v} (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS) :=
    adjS.leftAdjoint_preservesColimits
  haveI : PreservesColimitsOfSize.{v, v} ResP :=
    ⟨fun {_} _ => ⟨fun {_} => ⟨fun {_} hc => ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _
      (fun X => isColimitOfPreserves (ModuleCat.restrictScalars
        ((TauCeti.SheafOfModules.pushforwardRingIso (Over.forget V) R).inv.app X).hom)
        (isColimitOfPreserves (PresheafOfModules.evaluation R.obj
          (op ((Over.forget V).obj X.unop))) hc))⟩⟩⟩⟩
  set isoPresC : ResP.obj PC ≅ cokernel FMS :=
    (ResP.mapIso
      (((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).mapIso
        (((PresheafOfModules.constFunctor cocC).mapIso eMC).symm ≪≫
          PreservesCokernel.iso (PresheafOfModules.constFunctor cocC) dT)) ≪≫
        PreservesCokernel.iso (PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC)
          ((PresheafOfModules.constFunctor cocC).map dT))) ≪≫
      PreservesCokernel.iso ResP
        ((PresheafOfModules.pullback (F := 𝟭 C) (R := R.obj) φC).map
          ((PresheafOfModules.constFunctor cocC).map dT)) ≪≫
      HasColimit.isoOfNatIso (parallelPairIsoMk isoResK2 isoResI2 h1C (by simp)) with hisoPresCdef
  set isoPresS : (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
        ((PresheafOfModules.constFunctor cocS).obj extendM) ≅ cokernel FMS :=
    ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).mapIso
      (PreservesCokernel.iso (PresheafOfModules.constFunctor cocS) dV)) ≪≫
      PreservesCokernel.iso (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS)
        ((PresheafOfModules.constFunctor cocS).map dV) ≪≫
      HasColimit.isoOfNatIso (parallelPairIsoMk τKS τIS h1S (by simp)) with hisoPresSdef
  set ePb : ResP.obj PC ≅ (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
      ((PresheafOfModules.constFunctor cocS).obj extendM) :=
    isoPresC ≪≫ isoPresS.symm with hePbdef
  set PSmv : PresheafOfModules.{v} (R.over V).obj :=
    (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).obj
      ((PresheafOfModules.constFunctor cocS).obj MV) with hPSmvdef_main
  obtain ⟨PSmv', σ'MV, σ'ext, hisoσ'ext, heisoEpb, uExtIso, huExtIsodef, hσ'MVdef', hPSmvdef, hσ'ext_eq⟩ :=
    existsRestrict_sigmaAux R hT V MV extendM PC ePb
  haveI : IsIso σ'ext := hisoσ'ext
  haveI : IsIso (ePb.inv.app (op (Over.mk (𝟙 V)))) := heisoEpb
  set σT : M ⟶ PC.obj (op T) :=
    unitC.app (op T) ≫
      (ModuleCat.restrictScalarsId' (φC.app (op T)).hom (by
        rw [hφCdef, constantPresheafAdj_counit_app_app,
          show hT.from T = 𝟙 T from hT.hom_ext _ _, op_id, R.obj.map_id]; rfl)).hom.app _ with hσTdef
  have hσTε : σT ≫ εP.app (op T) = 𝟙 M := by
    obtain ⟨-, hunit⟩ := assocSheaf_unit_app_eq_toSheafify R hT M
    have htri := (associatedSheafAdjunction R hT).right_triangle_components F
    calc σT ≫ εP.app (op T)
        = σT ≫ (PresheafOfModules.toSheafify (𝟙 R.obj)
            (CategoryTheory.toSheafify J PC.presheaf)).app (op T) ≫
          ((associatedSheafAdjunction R hT).counit.app F).val.app (op T) := by
          rw [hεPdef, PresheafOfModules.comp_app]
      _ = (associatedSheafAdjunction R hT).unit.app M ≫
          ((associatedSheafAdjunction R hT).counit.app F).val.app (op T) := by
          have hσ : σT ≫ (PresheafOfModules.toSheafify (𝟙 R.obj)
              (CategoryTheory.toSheafify J PC.presheaf)).app (op T) =
            (associatedSheafAdjunction R hT).unit.app M := hunit.symm
          rw [← Category.assoc σT _ _, hσ]
      _ = 𝟙 M := htri
  have hkey : unitC.app (op V) ≫ (ModuleCat.restrictScalars ρhom).map (εP.app (op V)) =
      F.val.map (hT.from V).op := by
    ext m
    simp only [ModuleCat.comp_apply]
    change εP.app (op V) (unitC.app (op V) m) = F.val.map (hT.from V).op m
    have hU : εP.app (op V) (unitC.app (op V) m) =
        εP.app (op V) (PC.map (hT.from V).op (unitC.app (op T) m)) := by
      congr 1
      have h2 := congrArg (fun (k : ((PresheafOfModules.constFunctor cocC).obj M).obj (op T) ⟶
          ((PresheafOfModules.pushforward (F := 𝟭 C) φC).obj PC).obj (op V)) => k m)
        (unitC.naturality (hT.from V).op)
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h2
      exact h2
    have hε : εP.app (op V) (PC.map (hT.from V).op (unitC.app (op T) m)) =
        F.val.map (hT.from V).op (εP.app (op T) (unitC.app (op T) m)) :=
      congrArg (fun (k : PC.obj (op T) ⟶ (ModuleCat.restrictScalars ρhom).obj
        (F.val.obj (op V))) => k (unitC.app (op T) m)) (εP.naturality (hT.from V).op)
    have hT1 : εP.app (op T) (unitC.app (op T) m) = m :=
      congrArg (fun (k : M ⟶ F.val.obj (op T)) => k m) hσTε
    rw [hU, hε, hT1]
  have hpres : ∀ m : ↥M, ePb.inv.app (op (Over.mk (𝟙 V)))
      (σ'ext (cokernel.π dV (Finsupp.single m 1))) = unitC.app (op V) m :=
    existsRestrict_hpres_aux R hT V F M KT φC φS pT hpTdef freeKT dT freeKV dV eMC heMCfac extendM hextendMdef FMS isoResI isoResI_hom_app τIS τKS τIC isoConstITC isoConstIVS eIC eIS hτISdef hτICdef isoResI2 isoResK2 hisoResI2def isoConstITC_hom_app isoConstIVS_hom_app unit_pullback_map_app genC genS h1C h1S isoPresC isoPresS ePb hePbdef hisoPresCdef hisoPresSdef σ'ext hσ'ext_eq unitC rfl
  set uM : M ⟶ (ModuleCat.restrictScalars ρhom).obj extendM :=
    unitC.app (op V) ≫ ((ModuleCat.restrictScalars ρhom).mapIso uExtIso).inv with huMdef
  set θinv : MV ⟶ extendM := (Equiv.ofBijective
    (fun g : MV ⟶ extendM => F.val.map (hT.from V).op ≫
      (ModuleCat.restrictScalars ρhom).map g) (hc extendM)).symm uM with hθinvdef
  have hθinvprop : F.val.map (hT.from V).op ≫
      (ModuleCat.restrictScalars ρhom).map θinv = uM := by
    have h := (Equiv.ofBijective
      (fun g : MV ⟶ extendM => F.val.map (hT.from V).op ≫
        (ModuleCat.restrictScalars ρhom).map g) (hc extendM)).apply_symm_apply uM
    exact h
  set θhom : extendM ⟶ MV := uExtIso.hom ≫ εP.app (op V) with hθhomdef
  have hθinvhom : θinv ≫ θhom = 𝟙 MV := by
    apply (hc MV).injective
    show F.val.map (hT.from V).op ≫ (ModuleCat.restrictScalars ρhom).map (θinv ≫ θhom) =
      F.val.map (hT.from V).op ≫ (ModuleCat.restrictScalars ρhom).map (𝟙 MV)
    rw [Functor.map_comp, ← Category.assoc, hθinvprop, huMdef, hθhomdef, Functor.map_comp,
      Category.assoc (unitC.app (op V)) ((ModuleCat.restrictScalars ρhom).mapIso uExtIso).inv,
      ← Category.assoc ((ModuleCat.restrictScalars ρhom).mapIso uExtIso).inv]
    simp only [Functor.mapIso_inv, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.comp_id, Category.id_comp]
    exact hkey
  have hθhominv : θhom ≫ θinv = 𝟙 extendM := by
    have huExtHom : ∀ m : ↥M, uExtIso.hom (cokernel.π dV (Finsupp.single m 1)) =
        unitC.app (op V) m := by
      intro m
      have h := hpres m
      simp only [huExtIsodef, Iso.trans_hom, asIso_hom, PresheafOfModules.comp_app,
        ModuleCat.comp_apply] at h ⊢
      exact h
    have e1 : ∀ m : ↥M, θhom (cokernel.π dV (Finsupp.single m 1)) =
        F.val.map (hT.from V).op m := by
      intro m
      calc θhom (cokernel.π dV (Finsupp.single m 1))
          = εP.app (op V) (uExtIso.hom (cokernel.π dV (Finsupp.single m 1))) := rfl
        _ = εP.app (op V) (unitC.app (op V) m) := by
            rw [huExtHom m]
        _ = F.val.map (hT.from V).op m :=
            congrArg (fun (k : M ⟶ (ModuleCat.restrictScalars ρhom).obj
              (F.val.obj (op V))) => k m) hkey
    have e2 : ∀ m : ↥M, θinv (F.val.map (hT.from V).op m) =
        cokernel.π dV (Finsupp.single m 1) := by
      intro m
      calc θinv (F.val.map (hT.from V).op m) = uM m :=
            congrArg (fun (k : M ⟶ (ModuleCat.restrictScalars ρhom).obj extendM) => k m)
              hθinvprop
        _ = ((ModuleCat.restrictScalars ρhom).mapIso uExtIso).inv
              (unitC.app (op V) m) := rfl
        _ = cokernel.π dV (Finsupp.single m 1) := by
            rw [← huExtHom m]
            have h2 := congrArg (fun (k : (ModuleCat.restrictScalars ρhom).obj extendM ⟶
                (ModuleCat.restrictScalars ρhom).obj extendM) =>
              k (cokernel.π dV (Finsupp.single m 1)))
              (Iso.hom_inv_id ((ModuleCat.restrictScalars ρhom).mapIso uExtIso))
            simpa [ModuleCat.comp_apply] using h2
    rw [← cancel_epi (cokernel.π dV)]
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro m
    apply LinearMap.ext_ring
    change θinv (θhom (cokernel.π dV (Finsupp.single m 1))) =
      cokernel.π dV (Finsupp.single m 1)
    rw [e1, e2]
  set θ : extendM ≅ MV := ⟨θhom, θinv, hθhominv, hθinvhom⟩ with hθdef
  have hunitMV : (associatedSheafAdjunction (R.over V) hT').unit.app MV =
      σ'MV ≫ (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) PSmv.presheaf)).app
        (op (Over.mk (𝟙 V))) := by
    exact existsRestrict_hunitMV_aux R hT V MV σ'MV hσ'MVdef'
  set e1 : ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj PC).over V ≅
      (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).obj
        (ResP.obj PC) :=
    TauCeti.SheafOfModules.overSheafificationIso R PC V with he1def
  set e2 := (PresheafOfModules.sheafification (R := R.over V)
    (𝟙 (R.over V).obj)).mapIso ePb with he2def
  set e3 := (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).mapIso
    ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).mapIso
      ((PresheafOfModules.constFunctor cocS).mapIso θ)) with he3def
  have he3inv : (e3.inv).val.app (op (Over.mk (𝟙 V))) =
      ((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map
        ((PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS).map
          ((PresheafOfModules.constFunctor cocS).map θinv))).val.app
        (op (Over.mk (𝟙 V))) :=
    congrArg (fun k => k.val.app (op (Over.mk (𝟙 V))))
      (existsRestrict_mapIsoInv3_aux (PresheafOfModules.constFunctor cocS)
        (PresheafOfModules.pullback (F := 𝟭 (Over V)) (R := (R.over V).obj) φS)
        (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)) θ)
  have he2inv : (e2.inv).val.app (op (Over.mk (𝟙 V))) =
      ((PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)).map
        ePb.inv).val.app (op (Over.mk (𝟙 V))) :=
    congrArg (fun k => k.val.app (op (Over.mk (𝟙 V))))
      (existsRestrict_mapIsoInv_aux
        (PresheafOfModules.sheafification (R := R.over V) (𝟙 (R.over V).obj)) ePb)
  have hstep3 : (PresheafOfModules.toSheafify (𝟙 (R.over V).obj)
        (CategoryTheory.toSheafify (J.over V) (ResP.obj PC).presheaf)).app
        (op (Over.mk (𝟙 V))) ≫
        (e1.inv.val.app (op (Over.mk (𝟙 V))) ≫
          ((SheafOfModules.overFunctor R V).map
            ((associatedSheafAdjunction R hT).counit.app F)).val.app
            (op (Over.mk (𝟙 V)))) = εP.app (op V) :=
    existsRestrict_hstep3_aux R hT V F εP hεPdef
  refine ⟨e1 ≪≫ e2 ≪≫ e3, ?_⟩
  exact existsRestrict_final_aux R hT V F extendM PC σ'MV σ'ext θ uExtIso ePb e1 e2 e3 he3inv he2inv huExtIsodef hσ'MVdef' hσ'ext_eq hunitMV εP hstep3 θ.inv_hom_id

end HodgeAtoms.Stack
