module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_affine_chart_local_generators
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFreeLocal

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A quasi-coherent module on a Deligne–Mumford stack whose sections over every member of a
covering family of affine étale charts are finitely generated projective is finite locally free. -/
theorem stack_isFiniteLocallyFree_of_affine_chart_sections_finiteProjective
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (hM : M.IsQuasicoherent)
    {ι : Type (u + 1)}
    (U : ι → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : ∀ i, IsAffineEtaleObject (U i))
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop U)
    (hsec : ∀ i : ι,
      Module.Finite
        ((structureSheaf X.toSchPseudofunctor).obj.obj (op (U i)))
        (M.val.obj (op (U i))) ∧
      Module.Projective
        ((structureSheaf X.toSchPseudofunctor).obj.obj (op (U i)))
        (M.val.obj (op (U i)))) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u + 1, u + 1, u + 1} M := by
  refine Stacks.SheafOfModules.LocalKernel.isFiniteLocallyFree_of_coversTop M U hcov ?_
  intro i
  exact affineSlice_isFiniteLocallyFree_of_sections_finiteProjective X hX (U i) (hU i)
    (M.over (U i)) (sliceRestriction_isQuasicoherent M hM (U i)) (hsec i)

end HodgeAtoms.Stack
