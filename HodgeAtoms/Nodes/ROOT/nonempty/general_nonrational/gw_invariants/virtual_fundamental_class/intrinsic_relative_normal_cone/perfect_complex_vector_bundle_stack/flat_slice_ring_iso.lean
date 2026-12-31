module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ring_iso_components_natural

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

set_option backward.isDefEq.respectTransparency false in
/-- The structure sheaf on the slice is the pullback of the big structure sheaf. -/
@[blueprint "flat_slice_ring_iso"]
theorem flatSlice_ringIso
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
    let Rlift := (commRingSheafUniverseLift.{1, 0, 0, max 1 v u w} (AlgebraicGeometry.Scheme.bigStructureSheaf V)).obj
    ∃ (r : W.obj ≅ p.op ⋙ Rlift ⋙ forget₂ CommRingCat.{max 1 v u w} RingCat.{max 1 v u w}), True := by
  refine ⟨?_, True.intro⟩
  refine NatIso.ofComponents
    (fun X => flatSlice_ringIsoComponents F site U X) ?_
  intro X Y f
  exact flatSlice_ringIsoComponents_natural F site U f

end HodgeAtoms.Stack
