module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Injectivity on structure-sheaf sections is preserved under flat base change. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_overlap_etale_base_descent_pullback_sections_injective"]
theorem glueWellNighAffine_localOverlap_etaleBaseDescent_pullback_sections_injective
    (U V : Scheme.{u}) (hU : IsAffine U) (hV : IsAffine V)
    (q : V ⟶ U) (hq : ∀ O : U.Opens, Function.Injective (q.app O))
    (S : Scheme.{u}) (ψ : S ⟶ U) (hψ : Flat ψ) :
    ∀ W : S.Opens, Function.Injective ((pullback.fst ψ q).app W) := by
  have : IsSchemeTheoreticallyDominant q := by
    rw [isSchemeTheoreticallyDominant_iff]
    ext W : 2
    rw [Scheme.Hom.ker_apply]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (hq W.1)
  exact fun W => (pullback.fst ψ q).app_injective W

end HodgeAtoms.Stack
