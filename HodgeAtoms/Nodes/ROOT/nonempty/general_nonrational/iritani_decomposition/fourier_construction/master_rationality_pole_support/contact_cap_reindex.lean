module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_bundle
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Reindex the term of a homogeneous contact polynomial applied after q cotangent
caps so the divisor and character caps start in the degrees used for pushforward. -/
theorem contact_cap_reindex {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (N L χ : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) N]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) χ]
    (m : ℤ) (x : rationalChowGroup Y.X m) (q k i e D : ℕ) (hi : i + k = D) :
    let m₀ := m - q - ((e + 1 + D : ℕ) : ℤ)
    let r := i + 1
    rationalChowReindex (show m - q - k - r - e = m₀ by omega)
      (firstChernChowOperationIter Y hY χ e (m - q - k - r)
        (firstChernChowOperationIter Y hY N r (m - q - k)
          (firstChernChowOperationIter Y hY L k (m - q)
            (firstChernChowOperationIter Y hY L q m x)))) =
    rationalChowReindex (show m₀ + e + r - r - e = m₀ by omega)
      (firstChernChowOperationIter Y hY χ e (m₀ + e + r - r)
        (firstChernChowOperationIter Y hY N r (m₀ + e + r)
          (rationalChowReindex (show m - ((q + k : ℕ) : ℤ) = m₀ + e + r by omega)
            (firstChernChowOperationIter Y hY L (q + k) m x)))) := by
  intro m₀ r
  rw [firstChernChowOperationIter_add Y hY L k q m x]
  have move (B : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) B]
      (a : ℕ) {u v : ℤ} (h : u = v) (y : rationalChowGroup Y.X u) :=
    firstChernChowOperationIter_reindex Y hY B a h (congrArg (· - (a : ℤ)) h) y
  simp only [move, rationalChowReindex_trans]

end HodgeAtoms.Stack
