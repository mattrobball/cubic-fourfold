module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An invertible sheaf of modules on the small étale site of a stack in groupoids has constant
rank `1`. -/
theorem etaleModuleHasRank_one_of_isInvertible
    {Y : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    [hMInv : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.toSchPseudofunctor) M] :
    EtaleModuleHasRank M 1 := by
  obtain ⟨q, hq⟩ := hMInv.exists_isInvertible
  refine EtaleModuleHasRank.intro q hq.isLocallyFreeData ?_
  intro i
  let α := (q.generators i).I
  have hα_nonempty : Nonempty α := hq.basisNonempty i
  have hα_sub : Subsingleton α := hq.basisSubsingleton i
  refine ⟨Equiv.ofBijective (fun _ : α => (0 : Fin 1)) ?_⟩
  constructor
  · intro x y _
    exact hα_sub.elim _ _
  · intro j
    refine ⟨Classical.choice hα_nonempty, ?_⟩
    apply Fin.ext
    omega

end HodgeAtoms.Stack
