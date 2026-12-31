module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Comma.Over.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The structure presheaf on the total site restricts to global functions on the slice scheme. -/
@[blueprint "flat_slice_carrier_presheaf_restriction"]
theorem flatSlice_carrierPresheaf_restriction
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : F.CoGrothendieck) :
    let p := Over.post (X := U) (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward U.base
    (Over.forget U).op ⋙ site.carrierSheaf.obj =
      p.op ⋙ (Over.forget U.base.left).op ⋙ Scheme.Γ := by
  dsimp only
  rw [site.carrierSheaf_eq]
  let q := Over.post (X := U) (Pseudofunctor.CoGrothendieck.forget F)
  exact congrArg (fun G : Over U ⥤ Scheme => G.op ⋙ Scheme.Γ)
    (show q ⋙ Over.forget U.base ⋙ Over.forget S =
        q ⋙ Over.iteratedSliceForward U.base ⋙ Over.forget U.base.left from
      congrArg (q ⋙ ·) (Over.iteratedSliceForward_forget U.base).symm)

end HodgeAtoms.Stack
