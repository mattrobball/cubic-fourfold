module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api

@[expose] public section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A sheaf of `𝒪_Y`-modules on the small étale site of a pseudofunctor `Y` on schemes that has
constant rank `1` in the sense of `EtaleModuleHasRank` is invertible in the sense of
`TauCeti.SheafOfModules.IsInvertible`. -/
@[blueprint "etale_module_has_rank_one_is_invertible"]
theorem etaleModuleHasRank_one_isInvertible
    {Y : SchPseudofunctor.{u}}
    (F : SheafOfModules.{u + 1} (structureSheaf Y))
    (hF : EtaleModuleHasRank F 1) :
    TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y) F := by
  obtain ⟨q, hfree, hfin⟩ := hF.exists_frames
  constructor
  exact ⟨q,
    { isLocallyFreeData := hfree
      basisNonempty := fun i => ⟨(hfin i).some.symm 0⟩
      basisSubsingleton := fun i => (hfin i).some.injective.subsingleton }⟩

end HodgeAtoms.Stack
