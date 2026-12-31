module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank

/-!
Introduction and elimination API for `EtaleModuleHasRank`, whose body is not exposed: a sheaf of
modules has étale module rank `r` exactly when it has locally free generator data all of whose
generator index types are in bijection with `Fin r`.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Introduction: locally free generator data with all index types in bijection with `Fin r`
gives étale module rank `r`. -/
theorem EtaleModuleHasRank.intro {Y : SchPseudofunctor.{u}}
    {F : SheafOfModules.{u + 1} (structureSheaf Y)} {r : ℕ}
    (q : F.LocalGeneratorsData.{u + 1}) (hq : q.IsLocallyFreeData)
    (hrank : ∀ i, Nonempty ((q.generators i).I ≃ Fin r)) : EtaleModuleHasRank F r :=
  ⟨q, hq, hrank⟩

/-- Elimination: étale module rank `r` provides locally free generator data with all index types
in bijection with `Fin r`. -/
theorem EtaleModuleHasRank.exists_frames {Y : SchPseudofunctor.{u}}
    {F : SheafOfModules.{u + 1} (structureSheaf Y)} {r : ℕ} (h : EtaleModuleHasRank F r) :
    ∃ q : F.LocalGeneratorsData.{u + 1}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin r) :=
  h

end HodgeAtoms.Stack
