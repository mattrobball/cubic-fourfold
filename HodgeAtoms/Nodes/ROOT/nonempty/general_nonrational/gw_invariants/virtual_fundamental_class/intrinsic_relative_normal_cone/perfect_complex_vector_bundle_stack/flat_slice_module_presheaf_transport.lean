module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

section

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{w} F.CoGrothendieck)

variable (r : (ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)).obj ≅
      ((Over.post (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
        Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
        Over.iteratedSliceForward ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj U).base).op ⋙
       (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w}
          (AlgebraicGeometry.Scheme.bigStructureSheaf ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj U).base.left)).obj ⋙
       forget₂ CommRingCat.{max 1 v u w} RingCat.{max 1 v u w}))

/-- Restrict the universe-lifted chart module presheaves along the slice ring isomorphism. -/
def flatSlice_modulePresheafTransportFunctor :
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    let R := (Scheme.bigRingCatSheaf V).obj
    QuasicoherentSheaf V ⥤ PresheafOfModules.{max 1 v u w} W.obj := by
  intro W q V p R
  let RliftRing :=
    p.op ⋙ (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w}
      (AlgebraicGeometry.Scheme.bigStructureSheaf V)).obj ⋙
      forget₂ CommRingCat.{max 1 v u w} RingCat.{max 1 v u w}
  let P : QuasicoherentSheaf V ⥤ (Over U)ᵒᵖ ⥤ AddCommGrpCat.{max 1 v u w} :=
    (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙
      Scheme.bigPresheafFunctor V ⋙ PresheafOfModules.toPresheaf R ⋙
      (Functor.whiskeringLeft _ _ _).obj p.op ⋙
      (Functor.whiskeringRight _ _ _).obj
        AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}
  let moduleInst (M : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ) :
      Module (RliftRing.obj B) ((P.obj M).obj B) :=
    Module.compHom
      (ULift.{max 1 v u w, 0} ((Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B)))
      (show ULift.{max 1 v u w, 0} (R.obj (p.op.obj B)) →+* R.obj (p.op.obj B) from
        ULift.ringEquiv.toRingHom)
  let H : QuasicoherentSheaf V ⥤ PresheafOfModules.{max 1 v u w} RliftRing :=
    { obj := fun M =>
        PresheafOfModules.ofPresheaf (P.obj M) (fun {B B'} f t s => by
          change ULift.up ((Scheme.Modules.bigPresheaf M.obj).map (p.op.map f)
              ((show R.obj (p.op.obj B) from t.down) •
                (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from s.down))) =
            ULift.up ((R.map (p.op.map f) (show R.obj (p.op.obj B) from t.down)) •
              (Scheme.Modules.bigPresheaf M.obj).map (p.op.map f)
                (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from s.down))
          congr 1
          exact (Scheme.Modules.bigPresheaf M.obj).map_smul (p.op.map f) t.down s.down)
      map := fun {M N} φ =>
        { app := fun B => ModuleCat.ofHom
            { toFun := (P.map φ).app B
              map_add' := fun x y => map_add ((P.map φ).app B).hom x y
              map_smul' := fun m x => by
                change ULift.up ((((Scheme.bigPresheafFunctor V).map
                    ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.map φ)).app (p.op.obj B))
                    ((show R.obj (p.op.obj B) from m.down) •
                      (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from x.down))) =
                  ULift.up ((show R.obj (p.op.obj B) from m.down) •
                    (((Scheme.bigPresheafFunctor V).map
                      ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.map φ)).app (p.op.obj B))
                      (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from x.down))
                congr 1
                exact (((Scheme.bigPresheafFunctor V).map
                  ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.map φ)).app (p.op.obj B)).hom.map_smul
                  m.down x.down }
          naturality := fun {X Y} f => by
            ext x
            exact congr($((P.map φ).naturality f) x) }
      map_id := fun M => by
        ext B x
        exact congr($(P.map_id M).app B x)
      map_comp := fun f g => by
        ext B x
        exact congr($(P.map_comp f g).app B x) }
  exact H ⋙ PresheafOfModules.restrictScalars r.hom

/-- Forgetting the transported actions recovers the lifted chart presheaves. -/
def flatSlice_modulePresheafTransportComparison :
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    let R := (Scheme.bigRingCatSheaf V).obj
    flatSlice_modulePresheafTransportFunctor F site U r ⋙ PresheafOfModules.toPresheaf W.obj ≅
    (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙
      Scheme.bigPresheafFunctor V ⋙ PresheafOfModules.toPresheaf R ⋙
      (Functor.whiskeringLeft _ _ _).obj p.op ⋙
      (Functor.whiskeringRight _ _ _).obj
        AddCommGrpCat.uliftFunctor.{max 1 v u w, 0} := by
  dsimp only
  exact NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- The presheaf transport is additive, and its comparison carries the transported action. -/
theorem flatSlice_modulePresheafTransport_properties :
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    let R := (Scheme.bigRingCatSheaf V).obj
    let G := flatSlice_modulePresheafTransportFunctor F site U r
    let e := flatSlice_modulePresheafTransportComparison F site U r
    G.Additive ∧
        ∀ (M : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ) (a : W.obj.obj B)
          (s : (G.obj M).obj B),
          (e.hom.app M).app B (a • s) =
            ULift.up
              ((show R.obj (p.op.obj B) from (r.hom.app B a).down) •
                (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from ((e.hom.app M).app B s).down)) := by
  intro W q V p R G e
  constructor
  · constructor
    intro M N f g
    ext B s
    change ULift.{max 1 v u w, 0} ((Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B)) at s
    change ULift.up ((((Scheme.bigPresheafFunctor V).map
        ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.map (f + g))).app (p.op.obj B)) s.down) =
      ULift.up ((((Scheme.bigPresheafFunctor V).map
        ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.map f)).app (p.op.obj B)) s.down +
        (((Scheme.bigPresheafFunctor V).map
        ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.map g)).app (p.op.obj B)) s.down)
    congr 1
    have hadd : (Scheme.Modules.pullback (p.op.obj B).unop.hom).map
        ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.map (f + g)) =
      (Scheme.Modules.pullback (p.op.obj B).unop.hom).map
        ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.map f) +
      (Scheme.Modules.pullback (p.op.obj B).unop.hom).map
        ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι.map g) := by
      rw [Functor.map_add]
      exact (Scheme.Modules.pullback (p.op.obj B).unop.hom).map_add
    exact congr($(hadd).app ⊤ s.down)
  · intro M B a s
    rfl

end

@[blueprint "flat_slice_module_presheaf_transport"]
theorem flatSlice_modulePresheafTransport
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{w} F.CoGrothendieck)
    (r : (ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)).obj ≅
      ((Over.post (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
        Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
        Over.iteratedSliceForward ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj U).base).op ⋙
       (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w}
          (AlgebraicGeometry.Scheme.bigStructureSheaf ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj U).base.left)).obj ⋙
       forget₂ CommRingCat.{max 1 v u w} RingCat.{max 1 v u w})) :
    let T := site.structureSheafAsSmall.{v, u, w}
    let W := ringCatSheaf (T.over U)
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    let R := (Scheme.bigRingCatSheaf V).obj
    ∃ (G : QuasicoherentSheaf V ⥤ PresheafOfModules.{max 1 v u w} W.obj),
      G.Additive ∧
      ∃ e : G ⋙ PresheafOfModules.toPresheaf W.obj ≅
        (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙
          Scheme.bigPresheafFunctor V ⋙ PresheafOfModules.toPresheaf R ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ⋙
          (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0},
        ∀ (M : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ) (a : W.obj.obj B)
          (s : (G.obj M).obj B),
          (e.hom.app M).app B (a • s) =
            ULift.up
              ((show R.obj (p.op.obj B) from (r.hom.app B a).down) •
                (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from ((e.hom.app M).app B s).down)) := by
  dsimp only
  obtain ⟨hadd, hsmul⟩ := flatSlice_modulePresheafTransport_properties F site U r
  exact ⟨flatSlice_modulePresheafTransportFunctor F site U r, hadd,
    flatSlice_modulePresheafTransportComparison F site U r, hsmul⟩

end HodgeAtoms.Stack
