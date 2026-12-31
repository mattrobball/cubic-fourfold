module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.product_height
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.product_witness
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- The two deformation parameters and the closed chart of their common zero,
relative to an étale chart of the bundle stack. -/
structure DoubleDeformationChart (K : Type) [Field K] (N : StackInGroupoids.{0}) (d : ℕ) where
  R : CommRingCat.{0}
  domain : IsDomain R
  alg : Algebra K R
  finite : letI := alg; Algebra.FiniteType K R
  I : Ideal R
  J : Ideal R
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
  dim : TauCeti.IsPureDimensional (d + r) (PrimeSpectrum R)
  t : Spec (.of (doubleExtRees I J ⧸ Ideal.span {u I J,v I J})) ⟶ V
  closed : AlgebraicGeometry.IsClosedImmersion t
end HodgeAtoms.Stack
