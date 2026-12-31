module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Sum
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The line bundle of the marking divisor on a pointed prestable curve has Euler degree equal
to the number of markings. -/
@[blueprint "stable_map_polarization_marking_degree"]
theorem stableMapPolarization_markingDegree
    (K : Type u) [Field K] (n : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n) :
    let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    InvertibleSheaf.eulerDegree K (InvertibleSheaf.dual I) = (n : ℤ) := by
  -- The marking divisor is finite over the base, and the total space over `Spec K` has
  -- finite-dimensional structure-sheaf cohomology in degrees `0` and `1` (it is proper).
  have : (InvertibleSheaf.trivial P.total).obj.IsFiniteType := by
    rw [InvertibleSheaf.trivial_obj]; infer_instance
  have : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial P.total).obj 0) :=
    finiteDimensional_cohomology_of_isProper K P.total _ 0
  have : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial P.total).obj 1) :=
    finiteDimensional_cohomology_of_isProper K P.total _ 1
  have hfin : IsFinite ((∏ i, (P.marking i).ker).subschemeι ≫ P.toBase) :=
    TauCeti.isFinite_prod_ker fun i => P.marking_comp_toBase i
  have : IsFinite ((∏ i, (P.marking i).ker).subschemeι ≫ (P.total ↘ Spec (.of K))) := by
    rw [P.over_eq_toBase]; exact hfin
  -- The degree of the dual line bundle is the finrank of the marking divisor.
  have hdeg :=
    P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf
      K (∏ i, (P.marking i).ker) (default : Spec (.of K))
  -- The finrank of the product divisor is the sum of the finranks of the single markings,
  -- each of which is `1`.
  have hrank : ((∏ i, (P.marking i).ker).subschemeι ≫ P.toBase).finrank
      (default : Spec (.of K)) = n := by
    have hsum := congrFun
      (finrank_prod_subschemeι_comp (Finset.univ) (fun i => (P.marking i).ker)
        (fun i _ => P.isRelativeEffectiveCartier_ker_marking i)) (default : Spec (.of K))
    rw [Finset.sum_apply] at hsum
    have hone : ∀ i : Fin n,
        (((P.marking i).ker).subschemeι ≫ P.toBase).finrank = 1 :=
      fun i => Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id (P.marking i)
        (P.marking_comp_toBase i)
    simp only [hone, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hsum
    exact hsum
  show InvertibleSheaf.eulerDegree K
      (InvertibleSheaf.dual
        P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf) =
    (n : ℤ)
  have hleft : InvertibleSheaf.eulerDegree K
      (InvertibleSheaf.dual
        P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf) =
      LineBundleClass.eulerDegree K
        (LineBundleClass.mk
          P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
    simp
  rw [hleft, hdeg, P.over_eq_toBase, hrank]

end HodgeAtoms
