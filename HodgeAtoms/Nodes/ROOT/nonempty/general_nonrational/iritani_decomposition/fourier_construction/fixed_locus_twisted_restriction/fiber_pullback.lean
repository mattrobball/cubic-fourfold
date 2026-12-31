module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapAbsoluteSquareAmplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

/-- Derived pullback keeps a distinguished triangle `K ⟶ A ⟶ B` distinguished, and keeps
`H⁰(A) ⟶ H⁰(B)` an epimorphism when `A` and `B` have no homology in positive degrees. -/
theorem bigJFixed_fiber_pullback {X W : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hW : IsDeligneMumford W) (v : StackInGroupoids.Hom W X)
    {K A B : DerivedCategory (DifferentialStackModules X)}
    {a : K ⟶ A} {j : A ⟶ B} {d : B ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk a j d ∈ distTriang _)
    (hA : A.IsLE 0) (hB : B.IsLE 0)
    (hj : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map j)) :
    (∃ d' : (dmStackDerivedPullback v hX hW).obj B ⟶
        ((dmStackDerivedPullback v hX hW).obj K)⟦(1 : ℤ)⟧,
      Triangle.mk ((dmStackDerivedPullback v hX hW).map a)
        ((dmStackDerivedPullback v hX hW).map j) d' ∈ distTriang _) ∧
    Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules W) 0).map
      ((dmStackDerivedPullback v hX hW).map j)) := by
  refine ⟨?_, dmStackDerivedPullback_map_epi_homology_zero_of_isLE hX hW _ _ v j hA hB hj⟩
  obtain ⟨hS, hTri⟩ := (CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing W.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism v hX hW)).1
  let : (dmStackDerivedPullback v hX hW).CommShift ℤ := hS
  let : (dmStackDerivedPullback v hX hW).IsTriangulated := hTri
  exact ⟨_, (dmStackDerivedPullback v hX hW).map_distinguished _ hT⟩

end HodgeAtoms
