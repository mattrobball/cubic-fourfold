module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_presheaf_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_presheaf_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ring_iso_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ring_iso_components_natural
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback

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

set_option backward.isDefEq.respectTransparency false in
/-- The transported module presheaves, regarded as sheaves on the slice. -/
private def flatSlice_moduleTransportFunctor :
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    QuasicoherentSheaf V ⥤ SheafOfModules.{max 1 v u w} W := by
  intro W q V
  let G₀ := flatSlice_modulePresheafTransportFunctor F site U r
  let e₀ := flatSlice_modulePresheafTransportComparison F site U r
  exact {
    obj M := ⟨G₀.obj M, (Presheaf.isSheaf_of_iso_iff (e₀.app M)).2
      (flatSlice_modulePresheaf_isSheaf F site U M)⟩
    map f := ⟨G₀.map f⟩
    map_id M := by apply SheafOfModules.hom_ext; simp
    map_comp f g := by apply SheafOfModules.hom_ext; simp }

/-- The underlying abelian presheaf comparison for the transported module sheaves. -/
private def flatSlice_moduleTransportComparison :
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    let R := (Scheme.bigRingCatSheaf V).obj
    let G := flatSlice_moduleTransportFunctor F site U r
    G ⋙ SheafOfModules.toSheaf W ⋙ sheafToPresheaf _ AddCommGrpCat.{max 1 v u w} ≅
    (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙ Scheme.bigPresheafFunctor V ⋙
      PresheafOfModules.toPresheaf R ⋙
      (Functor.whiskeringLeft _ _ _).obj p.op ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0} := by
  dsimp only
  exact (NatIso.ofComponents (fun _ => Iso.refl _) (by cat_disch)) ≪≫
    flatSlice_modulePresheafTransportComparison F site U r

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf transport is additive and respects the transported slice ring action. -/
private theorem flatSlice_moduleTransport_properties :
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    let R := (Scheme.bigRingCatSheaf V).obj
    let G := flatSlice_moduleTransportFunctor F site U r
    let e := flatSlice_moduleTransportComparison F site U r
    G.Additive ∧
      ∀ (M : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ) (a : W.obj.obj B)
        (s : ((G.obj M).val.obj B)),
        (e.hom.app M).app B (a • s) =
          ULift.up
            ((show R.obj (p.op.obj B) from (r.hom.app B a).down) •
              (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from ((e.hom.app M).app B s).down)) := by
  intro W q V p R G e
  obtain ⟨hG₀, hsmul⟩ := flatSlice_modulePresheafTransport_properties F site U r
  constructor
  · constructor
    intro M N f g
    apply SheafOfModules.hom_ext
    exact hG₀.map_add
  · intro M B a s
    change ((flatSlice_modulePresheafTransportComparison F site U r).hom.app M).app B (a • s) = _
    exact hsmul M B a s

end

set_option backward.isDefEq.respectTransparency false in
/-- Realization functor from quasi-coherent modules on V to modules on the slice. -/
@[blueprint "flat_slice_module_transport"]
theorem flatSlice_moduleTransport
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{w} F.CoGrothendieck)
    (r : (ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)).obj ≅
      ((Over.post (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
        Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
        Over.iteratedSliceForward ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj U).base).op ⋙
       (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w} (AlgebraicGeometry.Scheme.bigStructureSheaf ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj U).base.left)).obj ⋙
       forget₂ CommRingCat.{max 1 v u w} RingCat.{max 1 v u w})) :
    let T := site.structureSheafAsSmall.{v, u, w}
    let W := ringCatSheaf (T.over U)
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    let R := (Scheme.bigRingCatSheaf V).obj
    let Rlift := (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w} (AlgebraicGeometry.Scheme.bigStructureSheaf V)).obj
    ∃ (G : QuasicoherentSheaf V ⥤ SheafOfModules.{max 1 v u w} W),
      G.Additive ∧
      ∃ e : G ⋙ SheafOfModules.toSheaf W ⋙ sheafToPresheaf _ AddCommGrpCat.{max 1 v u w} ≅
        (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙ Scheme.bigPresheafFunctor V ⋙
          PresheafOfModules.toPresheaf R ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ⋙
          (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0},
        ∀ (M : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ) (a : W.obj.obj B)
          (s : ((G.obj M).val.obj B)),
          (e.hom.app M).app B (a • s) =
            ULift.up
              ((show R.obj (p.op.obj B) from (r.hom.app B a).down) •
                (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from ((e.hom.app M).app B s).down)) := by
  dsimp only
  obtain ⟨hadd, hsmul⟩ := flatSlice_moduleTransport_properties F site U r
  exact ⟨flatSlice_moduleTransportFunctor F site U r, hadd,
    flatSlice_moduleTransportComparison F site U r, hsmul⟩

end HodgeAtoms.Stack

end

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

/-- A chart realization together with its scalar and section identifications. -/
structure FlatSliceVectorModuleRealization
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{w} F.CoGrothendieck) where
  ringIso :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let R := (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w} (AlgebraicGeometry.Scheme.bigStructureSheaf V)).obj
    (ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)).obj ≅
      p.op ⋙ R ⋙ forget₂ CommRingCat.{max 1 v u w} RingCat.{max 1 v u w}
  ringIso_hom_app (B : (Over U)ᵒᵖ) :
    ringIso.hom.app B = (flatSlice_ringIsoComponents F site U B).hom
  functor :
    let V := ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj U).base.left
    QuasicoherentSheaf V ⥤
      SheafOfModules.{max 1 v u w} (ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U))
  additive : functor.Additive
  comparison :
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    functor ⋙ SheafOfModules.toSheaf W ⋙ sheafToPresheaf _ AddCommGrpCat.{max 1 v u w} ≅
      (SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙ Scheme.bigPresheafFunctor V ⋙
        PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}
  comparison_smul :
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    ∀ (M : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ)
      (a : W.obj.obj B) (s : ((functor.obj M).val.obj B)),
      (comparison.hom.app M).app B (a • s) =
        ULift.up
          ((show (Scheme.bigRingCatSheaf V).obj.obj (p.op.obj B) from
              (ringIso.hom.app B a).down) •
            (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from
              ((comparison.hom.app M).app B s).down))

/-- Realize chart modules on the slice using the canonical chart ring maps. -/
noncomputable def flatSlice_vectorModuleRealizationBundle
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{w} F.CoGrothendieck) :
    FlatSliceVectorModuleRealization F site U := by
  let r := NatIso.ofComponents (flatSlice_ringIsoComponents F site U)
    (fun f => flatSlice_ringIsoComponents_natural F site U f)
  obtain ⟨hadd, hsmul⟩ := flatSlice_moduleTransport_properties F site U r
  exact ⟨r, fun _ => rfl, flatSlice_moduleTransportFunctor F site U r, hadd,
    flatSlice_moduleTransportComparison F site U r, hsmul⟩

end HodgeAtoms.Stack
