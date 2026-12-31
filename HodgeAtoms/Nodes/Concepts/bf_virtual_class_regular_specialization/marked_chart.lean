module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_evaluation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.double_chart
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
/-- Coordinate ring of the product of the two normal cones. -/
noncomputable abbrev SpecializationFrame.tensorRing {R : Type} [CommRing R]
    (I J : Ideal R) : CommRingCat.{0} :=
  letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
  .of (I.AssociatedGraded ⊗[R] J.AssociatedGraded)
set_option backward.isDefEq.respectTransparency false in
/-- Coordinates on the stabilized smooth product, including the tensor
subscheme and the values of its two projections at field points. -/
structure MarkedSpecializationChart {K : Type} [Field K]
    {Y' Y B : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D : StackDeformationSpace i} {t : StackOver.Hom B Y}
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B.X}
    {hB : IsAlgebraicStack B.X} {M M₀ : StackFiniteLocallyFreeModule X}
    (δ : M₀.carrier ⟶ M.carrier) {N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (Z : ClosedSubstack N)
    (m : ∀ y, M.carrier.val.obj (op ((map π).obj y)))
    (s : N.toSchPseudofunctor.CoGrothendieck → D.total.X.toSchPseudofunctor.CoGrothendieck)
    (θ : ∀ y, (map D.projection.left).obj (s y) ⟶ (map t.left).obj ((map p).obj ((map π).obj y)))
    (d : ℕ) (W : SpecializationFrame D t p hB M) where
  domain : IsDomain (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤))
  alg : Algebra K (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤))
  finite : letI := alg; Algebra.FiniteType K (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤))
  U : Scheme.{0}
  compact : CompactSpace U
  V : Scheme.{0}
  τ : StackInGroupoids.Hom (schemeStack U) N
  etale : IsRepresentableWith (HoldsViaSome @Etale) τ
  q : V ⟶ U
  smooth : Smooth q
  integral : GeometricallyIntegral q
  r : ℕ
  pure : PureRelativeDimension r q
  dim : TauCeti.IsPureDimensional (d + r) (PrimeSpectrum (MvPolynomial (Fin W.q) Γ(W.W.P, ⊤)))
  ι : Spec (SpecializationFrame.tensorRing W.A W.G) ⟶ V
  closed : AlgebraicGeometry.IsClosedImmersion ι
  a : (map π).obj (schemePointObject τ) ⟶ W.W.point
  cut : ∀ (y : N.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ schemePointObject τ)
    (b : y.base ⟶ V), f.base = b ≫ q →
    (Z.objects.prop ⟨op y.base⟩ y.fiber ↔ ∃ l, l ≫ ι = b)
  eval : ∀ (y : N.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ schemePointObject τ)
    [IsAffine ((map π).obj y).base] {F : Type} [Field F] (ν : Γ(y.base, ⊤) ≃+* F)
    (z : SpecializationFrame.tensorRing W.A W.G ⟶ CommRingCat.of F),
    f.base = ((((map π).obj y).base.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingHom)) ≫
      Spec.map z ≫ ι) ≫ q →
    IsIso (θ y).base ∧ SpecializationFrameEvaluation W δ ((map π).map f ≫ a) (m y) (θ y) ν z.hom
end HodgeAtoms.Stack
