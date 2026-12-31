module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.Concepts.bf_full_cone_of_delta_epi.epi_surjective_on_affine
import HodgeAtoms.Nodes.Concepts.bf_full_cone_of_delta_epi.locally_surjective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pullback along any stack morphism preserves epimorphisms of vector bundles.
On the big site, the image of an affine test object still has the same affine base. -/
theorem stackFiniteLocallyFree_pullbackMap_epi {W Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) {M N : StackFiniteLocallyFreeModule Z}
    (φ : M.carrier ⟶ N.carrier) [Epi φ] :
    Epi (stackFiniteLocallyFree_pullbackMap p φ) := by
  apply Stacks.SheafOfModules.EpiMono.epi_of_isLocallySurjective
  rw [stackFiniteLocallyFree_pullbackMap_val]
  constructor
  intro V b
  refine GrothendieckTopology.superset_covering _ ?_ (generate_affineCover_mem_restrictedTopology V)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  let y : W.toSchPseudofunctor.CoGrothendieck :=
    ⟨V.base.affineCover.X i, (W.toSchPseudofunctor.map
      (V.base.affineCover.f i).op.toLoc).toFunctor.obj V.fiber⟩
  let z := (Pseudofunctor.CoGrothendieck.map p).obj y
  let : IsAffine z.base := inferInstanceAs (IsAffine (V.base.affineCover.X i))
  exact stackFiniteLocallyFree_epi_surjective_on_affine φ z _

end HodgeAtoms.Stack
