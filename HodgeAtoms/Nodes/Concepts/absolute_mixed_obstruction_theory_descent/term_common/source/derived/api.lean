module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cochain.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cochain.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory dmModulePullback_additive
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The natural-transformation comparison at a complex is the single-complex comparison. -/
theorem dmCochainPullbackComparison_app_eq {Y X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (K : CochainComplex (DifferentialStackModules X) ℤ) :
    (dmCochainPullbackComparison p hX hY).app K = dmPullbackCochainComparison p hX hY K := by
  rfl

unseal dmModulePullback in
/-- The comparison with termwise pullback is invertible at a complex of vector
bundles in degrees `-1` and `0`. -/
theorem dmPullbackCochainComparison_isIso_of_bounded {Y X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lo : C.IsStrictlyGE (-1)) (hi : C.IsStrictlyLE 0)
    (hneg : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (C.X (-1)))
    (hzero : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (C.X 0)) :
    IsIso (dmPullbackCochainComparison p hX hY C) := by
  haveI := lo
  haveI := hi
  have hFlat : ∀ i, _root_.Flat.{u + 1} (structureSheafCommRing X.toSchPseudofunctor) (C.X i) := by
    intro i
    by_cases h1 : i = -1
    · subst h1
      exact Sheaf.isFiniteLocallyFree_flat (structureSheafCommRing X.toSchPseudofunctor) (C.X (-1)) hneg
    by_cases h0 : i = 0
    · subst h0
      exact Sheaf.isFiniteLocallyFree_flat (structureSheafCommRing X.toSchPseudofunctor) (C.X 0) hzero
    apply Sheaf.isZero_flat
    by_cases hlt : i < -1
    · exact C.isZero_of_isStrictlyGE (-1) i hlt
    · exact C.isZero_of_isStrictlyLE 0 i (by omega)
  haveI : ∀ i, Limits.PreservesFiniteLimits (MonoidalCategory.tensorLeft (C.X i)) :=
    fun i => ((CategoryTheory.exactFunctor_iff _).mp (hFlat i)).1
  have hK : C.IsKFlat := CochainComplex.isKFlat_of_bounded_flat C (-1) 0
  exact HodgeAtoms.Stack.isIso_pullbackCochainComparison_of_flat
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism p hX hY) C hFlat hK

end HodgeAtoms
