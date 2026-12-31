module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ring_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the big fppf slice of a scheme chart, the realization of a quasi-coherent
module has sections given by the sections of its scheme pullbacks. This
identification is natural in the module and respects the scalar actions. -/
@[blueprint "flat_slice_vector_module_realization"]
theorem flatSlice_vectorModuleRealization
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{w} F.CoGrothendieck) :
    let T := site.structureSheafAsSmall.{v, u, w}
    let W := ringCatSheaf (T.over U)
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    let R := (Scheme.bigRingCatSheaf V).obj
    let Rlift := (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w} (AlgebraicGeometry.Scheme.bigStructureSheaf V)).obj
    ∃ (r : W.obj ≅ p.op ⋙ Rlift ⋙ forget₂ CommRingCat.{max 1 v u w} RingCat.{max 1 v u w})
      (G : QuasicoherentSheaf V ⥤ SheafOfModules.{max 1 v u w} W),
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
  obtain ⟨r, -⟩ := flatSlice_ringIso F site U
  obtain ⟨G, hAdd, e, hsc⟩ := flatSlice_moduleTransport F site U r
  exact ⟨r, G, hAdd, e, hsc⟩

end HodgeAtoms.Stack