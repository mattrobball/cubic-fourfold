module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.initial_span.api

public import Mathlib.Algebra.MvPolynomial.CommRing
public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack


/-- In the two polynomial charts, the ideal of the zero section over the smaller closed subscheme and the ideal of the coordinate subbundle restrict to the nested and initial centres. -/
theorem coneSpecialization_polynomialCentres {R G H σ δ : Type} [CommRing R] [CommRing G] [CommRing H]
    (I J : Ideal R) (le : I ≤ J) (α : σ → R) (ha : I = Ideal.span (Set.range α))
    (π : I.extendedReesAlgebra →+* G) (π' : J.extendedReesAlgebra →+* H)
    (f : MvPolynomial σ (R ⧸ I) →+* G) (g : MvPolynomial (σ ⊕ δ) (R ⧸ J) →+* H)
    (fc : ∀ a, f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (algebraMap R _ a))
    (fx : ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z)
    (gx : ∀ i z, tInv J * z = algebraMap R _ (α i) → g (MvPolynomial.X (.inl i)) = π' z) :
    let K := J.map ((MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)) ⊔
      Ideal.span (Set.range (MvPolynomial.X (R := R ⧸ I) (σ := σ)))
    let K' := Ideal.span (Set.range (fun i : σ => (MvPolynomial.X (.inl i) : MvPolynomial (σ ⊕ δ) (R ⧸ J))))
    K.map f = (nestedIdeal I J).map π ∧ K'.map g = (initialIdeal I J).map π' := by
  have eq : f.comp ((MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)) =
      π.comp (algebraMap R I.extendedReesAlgebra) := RingHom.ext fc
  constructor
  · rw [nestedIdeal_sup, Ideal.map_sup, Ideal.map_sup, Ideal.map_map, Ideal.map_map, eq,
      Ideal.map_span, ← Set.range_comp]
    exact congrArg (_ ⊔ ·) (coneSpecialization_initialSpan I I le_rfl α ha π _ fx).symm
  · rw [Ideal.map_span, ← Set.range_comp]
    exact (coneSpecialization_initialSpan I J le α ha π' _ gx).symm

end HodgeAtoms.Stack
