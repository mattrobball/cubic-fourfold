module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.Curves.Normalization

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Degree of a twisted pullback on an integral curve: the pullback of `A^⊗n ⊗ M`
has degree `n·deg(i^*A) + deg(i^*M)`. This isolates the pullback isomorphisms from the
global-generation and absolute-value steps. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree.pullback_twist_degree"]
theorem ample_dominates_degree_pullback_twist_degree
    {k : Type u} [Field k] {Y : Scheme.{u}} {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    (i : C ⟶ Y)
    (A M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (n : ℕ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj ((TauCeti.tensorPow A n).tensorProduct M)) =
      (n : ℤ) * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj A) +
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj M) ∧
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj ((TauCeti.tensorPow A n).tensorProduct M.dual)) =
      (n : ℤ) * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj A) +
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj M.dual) := by
  have hdim : topologicalKrullDim C ≤ (1 : ℕ) := by
    rw [AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one k]
    norm_num
  have hrel : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (d := 1) (C ↘ Spec (.of k))).2 hdim
  letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of k)) := hrel
  constructor
  · rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj ((TauCeti.tensorPow A n).tensorProduct M)), ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj A), ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj M), ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i ((TauCeti.tensorPow A n).tensorProduct M), ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i A, ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i M, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mul, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mul_of_isIntegral, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pow_of_isIntegral]
  · rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj ((TauCeti.tensorPow A n).tensorProduct M.dual)), ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj A), ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj M.dual), ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i ((TauCeti.tensorPow A n).tensorProduct M.dual), ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i A, ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i M.dual, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow, ← TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk M, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mul, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mul_of_isIntegral, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pow_of_isIntegral, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_inv_of_isIntegral]

end HodgeAtoms
