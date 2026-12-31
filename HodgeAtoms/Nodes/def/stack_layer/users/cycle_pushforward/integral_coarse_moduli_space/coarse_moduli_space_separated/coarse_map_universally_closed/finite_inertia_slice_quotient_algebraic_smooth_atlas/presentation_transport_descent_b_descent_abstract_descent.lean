module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Spaces.Representable.Bootstrap.SeparatedQuasiFiniteDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.Representable.Bootstrap.Unconditional
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentableProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget

/-!
# Abstract presheaf descent for the cover square

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent`:
in a cartesian square of presheaves on the big fppf site of `V` whose right-hand column
`g` is representable by algebraic spaces, surjective, flat and locally finitely presented,
and whose top row `a` is representable by algebraic spaces, smooth and surjective on
representing algebraic spaces, the bottom row `b` is representable by algebraic spaces,
smooth and surjective on representing algebraic spaces. Representability is Stacks Tag
0AMP (via the bootstrap theorem Stacks 04S6), and smoothness and surjectivity descend by
fppf locality at the target along the flat surjective cover `g`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Abstract descent along a flat, locally finitely presented, surjective cover of
presheaves: in a cartesian square as above, the bottom row is representable by algebraic
spaces and has the smooth and surjective properties on representing algebraic spaces. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_abstract_descent"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentAbstractDescent
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (V : Scheme.{u}) (hV : B.Contains V)
    {E F H : (Stacks.AlgebraicGeometry.BigFppfOver B V hV)ᵒᵖ ⥤ Type u}
    (a : E ⟶ F) (f : E ⟶ H)
    (g : F ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hV))))
    (b : H ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hV))))
    (sq : IsPullback a f g b)
    (hH : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B V hV) H)
    (hgRep : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B V hV g)
    (hgSurj : Stacks.AlgebraicGeometry.Space.HasProperty B V hV (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B V hV) g hgRep)
    (hgFlat : Stacks.AlgebraicGeometry.Space.HasProperty B V hV (Stacks.AlgebraicGeometry.Space.flatProperty B V hV) g hgRep)
    (hgLfp : Stacks.AlgebraicGeometry.Space.HasProperty B V hV
      (Stacks.AlgebraicGeometry.Space.locallyOfFinitePresentationProperty B V hV) g hgRep)
    (haRep : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B V hV a)
    (haSmooth : Stacks.AlgebraicGeometry.Space.HasProperty B V hV (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B V hV) a haRep)
    (haSurj : Stacks.AlgebraicGeometry.Space.HasProperty B V hV (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B V hV) a haRep) :
    ∃ hb : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B V hV b,
      Stacks.AlgebraicGeometry.Space.HasProperty B V hV (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B V hV) b hb ∧
      Stacks.AlgebraicGeometry.Space.HasProperty B V hV (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B V hV) b hb := by
  have hdescent : Stacks.AlgebraicGeometry.Space.IsRepresentabilityDescentAlongFlatSurjection B V hV :=
    Stacks.AlgebraicGeometry.Space.isRepresentabilityDescentAlongFlatSurjection_of_bootstrap B V hV
      (Stacks.AlgebraicGeometry.Space.isBootstrapAlgebraicSpaceAlongFlatSurjection B V hV)
  have hb : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B V hV b :=
    Stacks.AlgebraicGeometry.Space.isRepresentableByAlgebraicSpaces_of_isPullback_of_descent B V hV hdescent
      a f g b sq hH (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B V hV _).isSheaf
      hgRep hgSurj hgFlat hgLfp haRep
  have hsm : Stacks.AlgebraicGeometry.Space.HasProperty B V hV (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B V hV) b hb :=
    Stacks.AlgebraicGeometry.Space.hasProperty_of_isPullback_of_fppfCover.{u, u} B V hV _ a f g b sq hgRep hgSurj hgFlat
      hgLfp haRep haSmooth hb
  have hsu : Stacks.AlgebraicGeometry.Space.HasProperty B V hV (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B V hV) b hb :=
    Stacks.AlgebraicGeometry.Space.hasProperty_of_isPullback_of_fppfCover.{u, u} B V hV _ a f g b sq hgRep hgSurj hgFlat
      hgLfp haRep haSurj hb
  exact ⟨hb, hsm, hsu⟩

end HodgeAtoms.Stack
