module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A universally closed monomorphism of schemes that is locally of finite type is a
closed immersion (Stacks 04XV), hence surjective on stalks. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_overlap_etale_base_descent_surjectiveOnStalks_of_mono"]
theorem glueWellNighAffine_localOverlap_etaleBaseDescent_surjectiveOnStalks_of_mono
    {E S : Scheme.{u}} (ι : E ⟶ S) [Mono ι] [LocallyOfFiniteType ι]
    [UniversallyClosed ι] :
    SurjectiveOnStalks ι := by
  have : IsProper ι := ⟨⟩
  have : IsClosedImmersion ι :=
    (IsClosedImmersion.iff_isProper_and_mono ι).mpr ⟨inferInstance, inferInstance⟩
  infer_instance

end HodgeAtoms.Stack
