module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.realization_dual
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

/-- Evaluating `realizationEvPairing` on the image of a pure tensor of sections `x ⊗ₜ y`
under `Functor.LaxMonoidal.μ (SheafOfModules.forget _)`, transported to global sections on the
test scheme via `r.ringIso`, equals applying the pulled-back chart evaluation pairing to the
corresponding big sections. -/
theorem realizationEvPairing_eval_tmul
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{w} F.CoGrothendieck)
    (N : FiniteLocallyFreeSheaf
      (((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
        Pseudofunctor.CoGrothendieck.forget F).obj U).left)
    (B : (Over U)ᵒᵖ)
    (x : ((flatSlice_vectorModuleRealizationBundle F site U).functor.obj
      ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (FiniteLocallyFreeSheaf.dual N))).val.obj B)
    (y : ((flatSlice_vectorModuleRealizationBundle F site U).functor.obj
      ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj N)).val.obj B) :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let r := flatSlice_vectorModuleRealizationBundle F site U
    letI : MonoidalCategory (SheafOfModules.{max 1 v u w} W) :=
      TauCeti.SheafOfModules.monoidalCategory (site.structureSheafAsSmall.{v, u, w}.over U)
    letI : ∀ X : (Over U)ᵒᵖ, CommRing ↥(W.obj.obj X) := fun X =>
      inferInstanceAs (CommRing ↥((site.structureSheafAsSmall.{v, u, w}.over U).obj.obj X))
    let a : W.obj.obj B :=
      ((realizationEvPairing F site U N).val.app B).hom
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget W) _ _).app B (x ⊗ₜ y))
    let s_x := ((r.comparison.hom.app
      ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dual N))).app B x).down
    let s_y := ((r.comparison.hom.app
      ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj N)).app B y).down
    let evSym : (FiniteLocallyFreeSheaf.dual N).obj ⊗ N.obj ⟶ 𝟙_ V.Modules :=
      (β_ ((ihom N.obj).obj (𝟙_ V.Modules)) N.obj).hom ≫ (ihom.ev N.obj).app (𝟙_ V.Modules)
    (r.ringIso.hom.app B a).down =
      (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
        (((Scheme.Modules.pullback (p.obj B.unop).hom).map evSym).app ⊤
          (((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom)
              (FiniteLocallyFreeSheaf.dual N).obj N.obj).app ⊤)
            ((Functor.LaxMonoidal.μ
              (Scheme.Modules.sectionsFunctor (⊤ : (p.obj B.unop).left.Opens)) _ _).hom
              (s_x ⊗ₜ s_y)))) := by
  intro Q V p W r a s_x s_y evSym
  let _ : MonoidalCategory (SheafOfModules.{max 1 v u w} W) :=
    TauCeti.SheafOfModules.monoidalCategory (site.structureSheafAsSmall.{v, u, w}.over U)
  let _ : ∀ X : (Over U)ᵒᵖ, CommRing ↥(W.obj.obj X) := fun X =>
    inferInstanceAs (CommRing ↥((site.structureSheafAsSmall.{v, u, w}.over U).obj.obj X))
  let eN : (FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dual N) ⊗
      (FiniteLocallyFreeSheaf.toQuasicoherent V).obj N ⟶ 𝟙_ (QuasicoherentSheaf V) :=
    ObjectProperty.homMk evSym
  let u : ((flatSlice_vectorModuleRealizationBundle F site U).functor.obj
      (𝟙_ (QuasicoherentSheaf V))).val.obj B :=
    ((realizationUnitIso F site U).inv.val.app B).hom a
  have h1 : (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
      (((r.comparison.hom.app (𝟙_ (QuasicoherentSheaf V))).app B u).down) =
      (r.ringIso.hom.app B a).down := by
    have hu : u = a • (realizationUnitSection F site U).eval B := by
      dsimp only [u, V, Q]
      exact realizationUnitIso_inv_app F site U B a
    have hsmul := r.comparison_smul (𝟙_ (QuasicoherentSheaf V)) B a
      ((realizationUnitSection F site U).eval B)
    rw [hu, hsmul, realizationUnitSection_comparison F site U B]
    dsimp only
    show (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
      ((show Γ((p.obj B.unop).left, ⊤) from (r.ringIso.hom.app B a).down) •
        ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
          (1 : Γ((p.obj B.unop).left, ⊤)))) = _
    rw [Scheme.Modules.Hom.app_smul]
    have h1inv : (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
        ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
          (1 : Γ((p.obj B.unop).left, ⊤))) = (1 : Γ((p.obj B.unop).left, ⊤)) :=
      congr($((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv_hom_id).app ⊤
        (1 : Γ((p.obj B.unop).left, ⊤)))
    rw [h1inv, smul_eq_mul, mul_one]
  have hev : realizationEvPairing F site U N ≫ (realizationUnitIso F site U).inv =
      realizationTensorHom F site U _ _ ≫
        (flatSlice_vectorModuleRealizationBundle F site U).functor.map eN := by
    rw [realizationEvPairing_eq F site U N eN rfl, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  obtain ⟨t, ht_eq, ht_tmul⟩ := realizationTensorHom_eq F site U
    ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dual N))
    ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj N)
  have ht_forget : Functor.LaxMonoidal.μ (SheafOfModules.forget W) _ _ ≫
      (SheafOfModules.forget W).map (realizationTensorHom F site U
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dual N))
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj N)) = t := by
    refine (congrArg (· ≫ _) (TauCeti.SheafOfModules.forget_μ
      (site.structureSheafAsSmall.{v, u, w}.over U) _ _)).trans ?_
    refine (congrArg (_ ≫ (SheafOfModules.forget W).map ·) ht_eq).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·)
      (((SheafOfModules.forget W).map_comp _ _).symm.trans
        (congrArg (SheafOfModules.forget W).map (Iso.inv_hom_id_assoc _ _)))).trans ?_
    rw [SheafOfModules.forget_map]
    exact (congrArg (fun ψ => ψ ≫ ((PresheafOfModules.sheafification (𝟙 W.obj)).map t ≫
        (TauCeti.SheafOfModules.sheafificationIso W _).hom).val)
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app
        (site.structureSheafAsSmall.{v, u, w}.over U) _)).trans
      (TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom t)
  have hu2 : u = (((flatSlice_vectorModuleRealizationBundle F site U).functor.map eN).val.app B).hom
      (t.app B (x ⊗ₜ y)) := by
    change ((realizationUnitIso F site U).inv.val.app B).hom
      (((realizationEvPairing F site U N).val.app B).hom
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget W) _ _).app B (x ⊗ₜ y))) = _
    have hcomp : ((realizationUnitIso F site U).inv.val.app B).hom
        (((realizationEvPairing F site U N).val.app B).hom
          ((Functor.LaxMonoidal.μ (SheafOfModules.forget W) _ _).app B (x ⊗ₜ y))) =
        (((realizationEvPairing F site U N ≫ (realizationUnitIso F site U).inv).val.app B).hom)
          ((Functor.LaxMonoidal.μ (SheafOfModules.forget W) _ _).app B (x ⊗ₜ y)) := rfl
    rw [hcomp, hev]
    change (((flatSlice_vectorModuleRealizationBundle F site U).functor.map eN).val.app B).hom
      (((Functor.LaxMonoidal.μ (SheafOfModules.forget W) _ _ ≫
        (SheafOfModules.forget W).map (realizationTensorHom F site U _ _)).app B) (x ⊗ₜ y)) = _
    rw [ht_forget]
    rfl
  have hnat : ((r.comparison.hom.app (𝟙_ (QuasicoherentSheaf V))).app B
      ((((flatSlice_vectorModuleRealizationBundle F site U).functor.map eN).val.app B).hom
        (t.app B (x ⊗ₜ y)))).down =
      ((Scheme.Modules.pullback (p.obj B.unop).hom).map evSym).app ⊤
        (((r.comparison.hom.app _).app B (t.app B (x ⊗ₜ y))).down) := by
    have hn := ConcreteCategory.congr_hom
      (NatTrans.congr_app (r.comparison.hom.naturality eN) B) (t.app B (x ⊗ₜ y))
    exact congrArg ULift.down hn
  rw [← h1, hu2, hnat, ht_tmul B x y]
  rfl

end HodgeAtoms.Stack
