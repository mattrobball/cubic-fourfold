module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The slice classifying transformation retains the presented torsor, with
the component over the identity after the specified base transport. -/
@[blueprint "quotient_slice_forget_torsor_comparison"]
theorem quotientSliceForgetTorsorComparison {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let f := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
    let α := stackActionQuotientSliceForget G X A
    ∃ i : Pseudofunctor.CoGrothendieck.map α ≅ f, ∀ y,
      (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 y.base) (i.hom.app y) := by
  intro P H f α
  have groupoid (U : (Over S)ᵒᵖ) : IsGroupoid (H.obj ⟨U⟩) :=
    inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop))
  let p := Pseudofunctor.CoGrothendieck.forget H
  let i : Pseudofunctor.CoGrothendieck.map α ≅ f :=
    strongTransOfFibredFunctorIso groupoid f (eqToIso P.2.property)
  have hi := strongTransOfFibredFunctorIso_base groupoid f (eqToIso P.2.property)
  refine ⟨i, ?_⟩
  intro y
  let hb := Functor.congr_obj P.2.property y
  apply IsHomLift.of_fac p _ _ rfl hb
  calc
    𝟙 y.base = p.map (i.hom.app y) ≫ (eqToIso P.2.property).hom.app y := (hi y).symm
    _ = _ := by simp only [eqToIso.hom, eqToHom_app, eqToHom_refl, Category.id_comp]

end HodgeAtoms.Stack
