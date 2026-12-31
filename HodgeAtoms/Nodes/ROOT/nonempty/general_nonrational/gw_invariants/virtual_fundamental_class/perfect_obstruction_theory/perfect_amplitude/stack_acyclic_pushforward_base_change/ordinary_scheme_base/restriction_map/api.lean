module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The map of algebraic spaces under a Zariski restriction arrow is the inclusion of opens. -/
theorem zariskiRestrictionSiteFunctor_map_φ (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (a : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) {W V : U.Opens} (i : W ⟶ V) :
    ((zariskiRestrictionSiteFunctor Y U a ha).map i).φ =
      AlgSpace.ofScheme.map ((U.restrictFunctor ⋙ Over.forget U).map i) := by
  rfl

/-- The two-cell of a Zariski restriction arrow is the image of a morphism between points of
`U`. -/
theorem zariskiRestrictionSiteFunctor_map_α (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (a : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) {W V : U.Opens} (i : W ⟶ V)
    (B : Scheme.{u}ᵒᵖ) (x : ((zariskiRestrictionSiteFunctor Y U a ha).obj W).V.obj.obj B) :
    ∃ f : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι)).app ⟨B⟩).toFunctor.obj
          (ULift.up (Discrete.mk x)) ⟶
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map V.ι)).app ⟨B⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (((zariskiRestrictionSiteFunctor Y U a ha).map i).φ.hom.app B x))),
      (((zariskiRestrictionSiteFunctor Y U a ha).map i).α B x).hom =
        (a.app ⟨B⟩).toFunctor.map f := by
  refine ⟨eqToHom (congrArg (fun y => ULift.up.{u + 1} (Discrete.mk y))
    (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq U (U.restrictFunctor ⋙ Over.forget U)
      (fun W => W.ι) (fun i => Over.w (U.restrictFunctor.map i)) i B.unop x)), ?_⟩
  change (EtaleSiteHom.α (zariskiRestrictionMap Y U a ha i) B x).hom = _
  unfold zariskiRestrictionMap
  exact congrArg Iso.hom (etaleSiteHom_α_ofComponents _ _ _ B x)

end HodgeAtoms.Stack
