module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- For a short exact sequence `0 → E' → E → E'' → 0` of finite locally free sheaves of constant
ranks `a`, `c = a + b`, and `b` on a scheme `X`, the determinant of `E` is isomorphic to the
tensor product of the determinants of `E'` and `E''`. -/
@[blueprint "fixed_rank_determinant_short_exact_iso"]
theorem fixedRankDeterminantShortExactIso
    {X : Scheme.{u}}
    {a b c : ℕ} (h : c = a + b)
    (E' : FiniteLocallyFreeSheaf.FixedRank X a)
    (E : FiniteLocallyFreeSheaf.FixedRank X c)
    (E'' : FiniteLocallyFreeSheaf.FixedRank X b)
    (f : E'.obj.obj ⟶ E.obj.obj) (g : E.obj.obj ⟶ E''.obj.obj) (hfg : f ≫ g = 0)
    (hseq : (ShortComplex.mk f g hfg).ShortExact) :
    Nonempty (
      (FiniteLocallyFreeSheaf.determinant X c).obj E ≅
      InvertibleSheaf.tensorProduct
        ((FiniteLocallyFreeSheaf.determinant X a).obj E')
        ((FiniteLocallyFreeSheaf.determinant X b).obj E'')) := by
  subst h
  exact ⟨(FiniteLocallyFreeSheaf.determinantShortExactIso hseq).symm⟩

end HodgeAtoms
