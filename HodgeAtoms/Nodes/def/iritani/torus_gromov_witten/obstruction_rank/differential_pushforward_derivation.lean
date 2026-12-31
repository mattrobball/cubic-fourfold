module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

public section

open CategoryTheory PresheafOfModulesOfCommRing.DifferentialsConstruction
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Restriction by a continuous and cocontinuous functor identifies the
relative differential sheaves compatibly with their universal derivations. -/
theorem sheafDifferentialPair_pushforwardIso_derivation
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K] [F.IsCocontinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A R : Sheaf K CommRingCat.{w}} (α : A ⟶ R) :
    let g := (F.sheafPushforwardContinuous CommRingCat.{w} J K).map α
    ∃ e : (SheafOfModules.pushforward (F := F)
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{w} J K).obj (ringCatSheaf R)))).obj
        (sheafDifferentialPair α).1 ≅ (sheafDifferentialPair g).1,
      ∀ (T : Cᵒᵖ) (x : R.obj.obj (F.op.obj T)),
        e.hom.val.app T ((sheafDifferentialPair α).2.d x) = (sheafDifferentialPair g).2.d x := by
  intro g
  let Rring : Sheaf K RingCat.{w} := ringCatSheaf R
  let P := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom
  let hPresheaf :
      ((PresheafOfModules.pushforward (F := F)
          (𝟙 ((F.sheafPushforwardContinuous RingCat.{w} J K).obj Rring).obj)).obj P) ≅
      PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        ((F.sheafPushforwardContinuous CommRingCat.{w} J K).map α).hom :=
    PresheafOfModules.isoMk
      (fun T => ModuleCat.restrictScalarsId'App _ rfl (P.obj (F.op.obj T)))
      (fun {_ _} _ => by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)
  let hSheafNat :=
    TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J) (K := K) F Rring P
  let r := (F.sheafPushforwardContinuous RingCat.{w} J K).obj Rring
  let A := PresheafOfModules.sheafificationAdjunction.{w} (𝟙 r.obj)
  let t := TauCeti.SheafOfModules.pushforwardToSheafify (J := J) (K := K) F Rring P
  let e := hSheafNat ≪≫ (PresheafOfModules.sheafification (𝟙 r.obj)).mapIso hPresheaf
  refine ⟨e, ?_⟩
  intro T x
  let N := (SheafOfModules.pushforward (F := F) (𝟙 r)).obj (sheafDifferentialPair α).1
  have he : A.unit.app (relativeDifferentials' g.hom) ≫ e.inv.val = hPresheaf.inv ≫ t := by
    dsimp only [e, Iso.trans_inv, Functor.mapIso_inv, hSheafNat]
    rw [TauCeti.SheafOfModules.pushforwardSheafificationIso_inv]
    change A.unit.app _ ≫ ((PresheafOfModules.sheafification (𝟙 r.obj)).map hPresheaf.inv ≫
      (PresheafOfModules.sheafification (𝟙 r.obj)).map t ≫
      (TauCeti.SheafOfModules.sheafificationIso r N).hom).val = _
    erw [← Category.assoc ((PresheafOfModules.sheafification (𝟙 r.obj)).map hPresheaf.inv),
      ← Functor.map_comp]
    exact TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (M := N) (hPresheaf.inv ≫ t)
  have ht := TauCeti.SheafOfModules.toPresheaf_map_pushforwardToSheafify
    (J := J) (K := K) F Rring P
  have hx : e.inv.val.app T ((sheafDifferentialPair g).2.d x) =
      (sheafDifferentialPair α).2.d x := by
    refine (congrArg (fun k => (PresheafOfModules.Hom.app k T)
      ((derivation' g.hom).d x)) he).trans ?_
    have hh := NatTrans.congr_app ht T
    exact DFunLike.congr_fun (congrArg (fun k => k.hom) hh) ((derivation' α.hom).d x)
  rw [← hx]
  exact congrArg (fun k => k.val.app T ((sheafDifferentialPair g).2.d x)) e.inv_hom_id

end HodgeAtoms.Stack
