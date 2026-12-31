module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ring_iso_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ring_iso_components_natural.eqToHom_ulift_ring_natural

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

set_option backward.isDefEq.respectTransparency false in
@[blueprint "flat_slice_ring_iso_components_natural"]
theorem flatSlice_ringIsoComponents_natural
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
    ∀ {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y),
      W.obj.map f ≫ (flatSlice_ringIsoComponents F site U Y).hom =
        (flatSlice_ringIsoComponents F site U X).hom ≫
          (p.op ⋙ Rlift ⋙ forget₂ CommRingCat.{max 1 v u w} RingCat.{max 1 v u w}).map f := by
  intro T W q V p Rlift X Y f
  let U₀ : F.CoGrothendieck := q.obj U
  let hsite := flatSlice_ringedSchemeSite F site U₀
  let p₀ : Over U₀ ⥤ Over U₀.base.left :=
    Over.post (X := U₀) (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward U₀.base
  let Fsh := (Over.forget U₀).op ⋙ site.carrierSheaf.obj
  let Gsh := p₀.op ⋙ (Over.forget U₀.base.left).op ⋙ Scheme.Γ
  have hFG : Fsh = Gsh := hsite.2.2
  unfold flatSlice_ringIsoComponents
  dsimp only [id]
  exact eqToHom_ulift_ring_natural.{_, _, 0, max 1 v u w} hFG
    ((Over.post q).op.map f)

end HodgeAtoms.Stack
