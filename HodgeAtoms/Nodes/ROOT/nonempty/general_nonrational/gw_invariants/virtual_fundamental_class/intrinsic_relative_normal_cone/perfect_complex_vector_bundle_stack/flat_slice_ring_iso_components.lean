module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

@[blueprint "flat_slice_ring_iso_components"]
def flatSlice_ringIsoComponents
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
    let Rlift := (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w}
      (AlgebraicGeometry.Scheme.bigStructureSheaf V)).obj
    ∀ X : (Over U)ᵒᵖ, W.obj.obj X ≅
      (p.op ⋙ Rlift ⋙ forget₂ CommRingCat.{max 1 v u w} RingCat.{max 1 v u w}).obj X := by
  dsimp only
  intro X
  let T := site.structureSheafAsSmall.{v, u, w}
  let W := ringCatSheaf (T.over U)
  let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
  let V := (q.obj U).base.left
  let p : Over U ⥤ Over V := Over.post q ⋙
    Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (q.obj U).base
  let Rlift := (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w}
    (AlgebraicGeometry.Scheme.bigStructureSheaf V)).obj
  let hsite := flatSlice_ringedSchemeSite F site (q.obj U)
  let hx := congrArg (fun G => G.obj (op ((Over.post q).obj (unop X)))) hsite.2.2
  let e : ULift.{max (max 1 v u w) (max 1 u) v, 0}
      (site.carrierSheaf.obj.obj (op (q.obj (unop X).left))) ≃+*
      ULift.{max 1 v u w, 0} (Scheme.Γ.obj (op ((p.obj (unop X)).left))) :=
    (ULift.ringEquiv).trans
      ((CategoryTheory.Iso.commRingCatIsoToRingEquiv (eqToIso hx)).trans
        ULift.ringEquiv.symm)
  change RingCat.of
      (ULift.{max (max 1 v u w) (max 1 u) v, 0}
        (site.carrierSheaf.obj.obj (op (q.obj (unop X).left)))) ≅
    RingCat.of (ULift.{max 1 v u w, 0} (Scheme.Γ.obj (op (p.obj (unop X)).left)))
  exact e.toRingCatIso

end HodgeAtoms.Stack
