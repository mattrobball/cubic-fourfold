module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti
open scoped CartesianMonoidalCategory MonObj

namespace HodgeAtoms.Stack

universe u

variable {R : Type u} [CommRing R] {σ : Type u} [Finite σ]

/-- The character group-scheme map of a sum of characters is the pointwise product of the
character group-scheme maps. -/
theorem characterGroupSchemeMap_add (m n : σ →₀ ℤ) :
    (TauCeti.SplitTorus.characterGroupSchemeMap (R := R) (m + n)).hom.hom =
      (TauCeti.SplitTorus.characterGroupSchemeMap (R := R) m).hom.hom *
        (TauCeti.SplitTorus.characterGroupSchemeMap (R := R) n).hom.hom := by
  set e : (Spec (CommRingCat.of (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup σ)))).asOver
      (Spec (CommRingCat.of R)) ≅ (TauCeti.SplitTorus.groupScheme R σ).X :=
    eqToIso (congrArg (fun G : Grp (Over (Spec (CommRingCat.of R))) => G.X)
      (TauCeti.DiagonalizableGroup.groupScheme_def R
        (TauCeti.SplitTorus.characterGroup σ))).symm with hedef
  refine (cancel_epi e.hom).1 ?_
  rw [MonObj.comp_mul]
  apply EquivLike.injective
    (TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := R)
      (A := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup σ)))
  rw [map_mul,
    TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap,
    TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap,
    TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

end HodgeAtoms.Stack
