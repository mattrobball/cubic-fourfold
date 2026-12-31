module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.ProjectionFormula
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a finite dominant morphism of integral locally Noetherian schemes whose
pullback on function fields is bijective (a finite birational morphism, such as a
normalization), the order of a rational function at a codimension-one point is the
sum over the points above it of the residue degree times the order of the pullback
at those points. -/
@[blueprint "chow_scheme_ord_finsum_normalization_fibre"]
theorem schemeOrd_eq_finsum_normalization_fibre {T C : Scheme.{u}} [AlgebraicGeometry.IsIntegral T] [AlgebraicGeometry.IsIntegral C]
    [IsLocallyNoetherian T] [IsLocallyNoetherian C] (g : T ⟶ C) [IsFinite g] [IsDominant g]
    (hbij : Function.Bijective
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom)
    (φ : C.functionFieldˣ) (z : C) (hz : Order.coheight z = 1) :
    C.ord (φ : C.functionField) z =
      ∑ᶠ y : {y : T // g y = z}, (g.residueDegree y : ℤ) *
        T.ord ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom
          (φ : C.functionField)) y := by
  have hdeg : g.toRationalMap.topologicalDegree = 1 := by
    rw [Scheme.RationalMap.topologicalDegree_eq_one_iff_bijective,
      Scheme.Hom.functionFieldMap_toRationalMap]
    exact hbij
  have h := Scheme.Hom.finsum_residueDegree_mul_ord_functionFieldMap g hz φ
  rw [hdeg] at h
  simpa using h.symm

end HodgeAtoms.Stack
