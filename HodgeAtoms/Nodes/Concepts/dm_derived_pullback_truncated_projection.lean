module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Derived pullback is right t-exact. Truncating its image of the canonical
projection to degrees at least n therefore gives an isomorphism. -/
@[blueprint "dm_derived_pullback_truncated_projection"]
theorem dmDerivedPullbackTruncatedProjection {X F : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (K : DerivedCategory (DifferentialStackModules X)) (n : ℤ) :
    IsIso ((DerivedCategory.TStructure.t.truncGE n).map
      ((dmStackDerivedPullback i hX hF).map ((DerivedCategory.TStructure.t.truncGEπ n).app K))) := by
  have hStructures := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing F.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism i hX hF)
  obtain ⟨hShift, hTri⟩ := hStructures.1
  let _ : (dmStackDerivedPullback i hX hF).CommShift ℤ := hShift
  let _ : (dmStackDerivedPullback i hX hF).IsTriangulated := hTri
  let t := DerivedCategory.TStructure.t (C := DifferentialStackModules X)
  let t' := DerivedCategory.TStructure.t (C := DifferentialStackModules F)
  have hT := (dmStackDerivedPullback i hX hF).map_distinguished _
    (t.triangleLTGE_distinguished n K)
  have hle : t'.IsLE
      ((dmStackDerivedPullback i hX hF).mapTriangle.obj ((t.triangleLTGE n).obj K)).obj₁
      (n - 1) :=
    hStructures.2.1 (n - 1) ((t.truncLT n).obj K)
      (inferInstance : t.IsLE ((t.truncLT n).obj K) (n - 1))
  exact t'.isIso₂_truncGE_map_of_isLE _ hT (n - 1) n (by omega) hle

end HodgeAtoms
