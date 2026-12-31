module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}
  [∀ X, (J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M : SheafOfModules.{u} (ringCatSheaf R)} {X : C}

/-- Let `σ` be a finite basis of `M` over `X`, indexed by a linearly ordered type. Under the
basis of `⋀ⁿ M` over `X` induced by `σ` (restriction to the slice, the exterior power of `σ`,
and the free exterior power), the basis section indexed by `I` is, as a section of `⋀ⁿ M` over
`X`, the sheafified wedge of the sections `σ_i`, `i ∈ I`, in increasing order. -/
@[blueprint "generatingSectionsExteriorPowerSection"]
theorem generatingSectionsExteriorPowerSection
    (σ : (M.over X).GeneratingSections) [IsIso σ.π] [Finite σ.I] [LinearOrder σ.I] (n : ℕ)
    (I : Set.powersetCard σ.I n) :
    (_root_.SheafOfModules.overSectionsEquiv ((SheafOfModules.exteriorPower R n).obj M) X)
      ((σ.exteriorPower n).s (cast (σ.exteriorPower_I n).symm I)) =
      (SheafOfModules.exteriorPowerIso n M).inv.val.app (op X)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).obj M.val)).app (op X)
            (exteriorPower.ιMulti_family (R.obj.obj (op X)) n
              (fun i => (_root_.SheafOfModules.overSectionsEquiv M X) (σ.s i)) I)) := by
  classical
  rw [SheafOfModules.overSectionsEquiv_apply]
  let T : (Over X)ᵒᵖ := op (Over.mk (𝟙 X))
  let e : Fin n ↪o σ.I := (I : Finset σ.I).orderEmbOfFin (Set.powersetCard.card_eq I)
  -- The free exterior power sends the basis section `I` to the wedge of the basis sections.
  have hA : (SheafOfModules.exteriorPowerFreeIso (R := R.over X) σ.I n).inv.val.app T
      ((SheafOfModules.freeSection (R := ringCatSheaf (R.over X)) I).eval T) =
      (SheafOfModules.exteriorPowerIso n
          (SheafOfModules.free (R := ringCatSheaf (R.over X)) σ.I)).inv.val.app T
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (R.over X)).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := (R.over X).obj) n).obj
            (SheafOfModules.free (R := ringCatSheaf (R.over X)) σ.I).val)).app T
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := (R.over X).obj)
                (SheafOfModules.free (R := ringCatSheaf (R.over X)) σ.I).val T)
              (fun k => (SheafOfModules.freeSection (R := ringCatSheaf (R.over X)) (e k)).eval T))) := by
    let F := SheafOfModules.free (R := ringCatSheaf (R.over X)) σ.I
    let g := (SheafOfModules.presheafExteriorPowerFreeIso (R := R.over X) σ.I n).hom
    let x := ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := (R.over X).obj) F.val T)
      (fun k => (SheafOfModules.freeSection (R := ringCatSheaf (R.over X)) (e k)).eval T)
    have key : (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (R.over X)).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := (R.over X).obj) n).obj F.val) ≫
        ((SheafOfModules.exteriorPowerIso n F).inv ≫
          (SheafOfModules.exteriorPowerFreeIso (R := R.over X) σ.I n).hom).val = g := by
      rw [SheafOfModules.exteriorPowerFreeIso_hom, Iso.inv_hom_id_assoc]
      exact TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
        (R := ringCatSheaf (R.over X))
        (P := (PresheafOfModulesOfCommRing.exteriorPower (R := (R.over X).obj) n).obj F.val)
        (M := SheafOfModules.free (R := ringCatSheaf (R.over X)) (Set.powersetCard σ.I n)) g
    have hx : g.app T x = (SheafOfModules.freeSection (R := ringCatSheaf (R.over X)) I).eval T := by
      refine Eq.trans ?_ (SheafOfModules.presheafExteriorPowerFreeIso_hom_app_ιMulti_family
        (R := R.over X) σ.I n T I)
      rfl
    have hel : (SheafOfModules.exteriorPowerFreeIso (R := R.over X) σ.I n).hom.val.app T
        ((SheafOfModules.exteriorPowerIso n F).inv.val.app T
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (R.over X)).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := (R.over X).obj) n).obj F.val)).app T
              x)) = g.app T x := by
      rw [← key]
      rfl
    rw [← hx, ← hel]
    exact ((SheafOfModules.evaluation _ T).mapIso
      (SheafOfModules.exteriorPowerFreeIso (R := R.over X) σ.I n)).hom_inv_id_apply _
  -- Restriction to the slice is compatible with sheafified wedges.
  have hC : ∀ m : Fin n → PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op X),
      (SheafOfModules.overExteriorPowerIso n M X).inv.val.app T
        ((SheafOfModules.exteriorPowerIso (R := R.over X) n (M.over X)).inv.val.app T
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (R.over X)).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := (R.over X).obj) n).obj
              (M.over X).val)).app T
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := (R.over X).obj) (M.over X).val T) m))) =
      (SheafOfModules.exteriorPowerIso n M).inv.val.app (op X)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).obj M.val)).app (op X)
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op X)) m)) := by
    intro m
    let P := (PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).obj M.val
    let x := ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op X)) m
    let b := (SheafOfModules.exteriorPowerIso n M).inv.val.app (op X)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P).app
        (op X) x)
    suffices hb : (SheafOfModules.overExteriorPowerIso n M X).hom.val.app T b =
        (SheafOfModules.exteriorPowerIso (R := R.over X) n (M.over X)).inv.val.app T
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (R.over X)).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := (R.over X).obj) n).obj
              (M.over X).val)).app T
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := (R.over X).obj) (M.over X).val T) m)) by
      rw [← hb]
      exact ((SheafOfModules.evaluation _ T).mapIso
        (SheafOfModules.overExteriorPowerIso n M X)).hom_inv_id_apply _
    rw [SheafOfModules.overExteriorPowerIso_hom, SheafOfModules.pushforwardExteriorPowerIso_hom]
    let Q := (PresheafOfModules.pushforward (F := Over.forget X)
      (TauCeti.SheafOfModules.pushforwardRingIso (J := J.over X) (K := J) (Over.forget X)
        (ringCatSheaf R)).inv).obj P
    have s1 : ((TauCeti.SheafOfModules.pushforwardModule (J := J.over X) (K := J) (Over.forget X) R).map
        (SheafOfModules.exteriorPowerIso n M).hom).val.app T b =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P).app
          (op X) x := by
      exact ((SheafOfModules.evaluation _ (op X)).mapIso
        (SheafOfModules.exteriorPowerIso n M)).inv_hom_id_apply _
    have key2 :
        (PresheafOfModules.sheafificationAdjunction
            (𝟙 (((Over.forget X).sheafPushforwardContinuous RingCat.{u} (J.over X) J).obj
              (ringCatSheaf R)).obj)).unit.app Q ≫
          (TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over X) (K := J) (Over.forget X) (ringCatSheaf R)
            P).inv.val =
        TauCeti.SheafOfModules.pushforwardToSheafify (J := J.over X) (K := J) (Over.forget X) (ringCatSheaf R) P := by
      rw [TauCeti.SheafOfModules.pushforwardSheafificationIso_inv]
      exact TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom _
    have hpts : (TauCeti.SheafOfModules.pushforwardToSheafify (J := J.over X) (K := J) (Over.forget X) (ringCatSheaf R)
        P).app T x =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P).app
          (op X) x := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (TauCeti.SheafOfModules.toPresheaf_map_pushforwardToSheafify (J := J.over X) (K := J) (Over.forget X)
          (ringCatSheaf R) P) T) x
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
          (α := 𝟙 (ringCatSheaf R).obj) P) (op X)) x
      exact h1.trans h2.symm
    have s2 : (TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over X) (K := J) (Over.forget X)
        (ringCatSheaf R) P).hom.val.app T
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P).app
            (op X) x) =
        ((PresheafOfModules.sheafificationAdjunction
            (𝟙 (((Over.forget X).sheafPushforwardContinuous RingCat.{u} (J.over X) J).obj
              (ringCatSheaf R)).obj)).unit.app Q).app T x := by
      rw [← hpts, ← key2]
      exact ((SheafOfModules.evaluation _ T).mapIso
        (TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over X) (K := J) (Over.forget X) (ringCatSheaf R)
          P)).inv_hom_id_apply _
    refine (ConcreteCategory.comp_apply _ _ b).trans ?_
    erw [s1]
    refine (ConcreteCategory.comp_apply _ _ _).trans ?_
    erw [s2]
    refine (ConcreteCategory.comp_apply _ _ _).trans ?_
    refine congrArg _ ?_
    have nat := ConcreteCategory.congr_hom (congrArg (fun α => α.app T)
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf (TauCeti.SheafOfModules.pushforwardCommRing (J := J.over X) (K := J)
          (Over.forget X) R)).obj)).unit.naturality
        ((SheafOfModules.presheafPushforwardExteriorPowerIso (K := J.over X) (Over.forget X) n).hom.app
          M.val))) x
    have hh : ((SheafOfModules.presheafPushforwardExteriorPowerIso (K := J.over X)
        (Over.forget X) n).hom.app M.val).app T x = x := by
      rw [SheafOfModules.presheafPushforwardExteriorPowerIso_hom_app_app]
      rfl
    refine nat.symm.trans ?_
    refine (ConcreteCategory.comp_apply _ _ _).trans ?_
    erw [hh]
    rfl
  have hπ : ∀ i : σ.I, σ.π.val.app T
      ((SheafOfModules.freeSection (R := ringCatSheaf (R.over X)) i).eval T) =
      (_root_.SheafOfModules.overSectionsEquiv M X) (σ.s i) := by
    intro i
    rw [SheafOfModules.overSectionsEquiv_apply]
    have h := congrFun ((M.over X).freeHomEquiv.apply_symm_apply σ.s) i
    rw [SheafOfModules.freeHomEquiv_apply] at h
    rw [← h]
    rfl
  have hSec : (σ.exteriorPower n).s (cast (σ.exteriorPower_I n).symm I) =
      (SheafOfModules.GeneratingSections.equivOfIso
        ((SheafOfModules.overExteriorPowerIso n M X ≪≫
          (SheafOfModules.exteriorPower (R.over X) n).mapIso (asIso σ.π).symm ≪≫
            SheafOfModules.exteriorPowerFreeIso σ.I n).symm)
        (SheafOfModules.free.generatingSections _)).s I := by
    congr 1
    · exact SheafOfModules.GeneratingSections.exteriorPower_def σ n
    · exact (cast_heq_iff_heq _ _ _).mpr (by rfl)
  rw [hSec]
  change (SheafOfModules.overExteriorPowerIso n M X).inv.val.app T
    (((SheafOfModules.exteriorPower (R.over X) n).map σ.π).val.app T
      ((SheafOfModules.exteriorPowerFreeIso (R := R.over X) σ.I n).inv.val.app T
        ((SheafOfModules.freeSection (R := ringCatSheaf (R.over X)) I).eval T))) = _
  rw [hA, ← SheafOfModules.exteriorPowerMk_def]
  refine (congrArg (fun z => (SheafOfModules.overExteriorPowerIso n M X).inv.val.app T z)
    (SheafOfModules.exteriorPower_map_val_app_mk (R := R.over X) n σ.π T _)).trans ?_
  erw [SheafOfModules.exteriorPowerMk_def]
  have hfun : (fun i => σ.π.val.app T
      ((SheafOfModules.freeSection (R := ringCatSheaf (R.over X)) (e i)).eval T)) =
      fun k => (_root_.SheafOfModules.overSectionsEquiv M X) (σ.s (e k)) := funext fun k => hπ (e k)
  erw [hfun]
  exact hC _

end HodgeAtoms
