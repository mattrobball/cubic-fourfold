module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_smooth_expected_dimension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.EquivariantPerfectObstructionTheory

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Restriction to any DM stack preserves the degree-zero isomorphism from
the obstruction complex to the ordinary pullback of differentials. -/
theorem bigJFixed_restricted_iso {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {F : StackInGroupoids.{u}} (hF : IsDeligneMumford F)
    (i : StackInGroupoids.Hom F X.X)
    (E : RelativePerfectObstructionTheory X.toBase hX
      (schemeStack_isDeligneMumford S).isAlgebraicStack) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map
      ((dmStackDerivedPullback i hX hF).map
        (E.morphism ≫ dmCotangentToDifferentials (X := X) hX E.presentation) ≫
      dmDegreeZeroPullback i hX hF (dmBaseDifferentials hX X.toBase))) := by
  have hb := E.boundedAbove
  have hle : (DerivedCategory.Q.obj E.resolution).IsLE 0 :=
    (DerivedCategory.isLE_Q_obj_iff _ _).mpr (by infer_instance)
  have hd := isIso_homologyFunctor_zero_dmStackDerivedPullback_map i hX hF hle
    (M := dmDegreeZero (dmBaseDifferentials hX X.toBase)) (by infer_instance)
    (E.morphism ≫ dmCotangentToDifferentials (X := X) hX E.presentation) (by
      have hφ := E.isoH0
      have ht := isIso_homologyFunctor_zero_dmCotangentToDifferentials (X := X) hX E.presentation
      rw [Functor.map_comp]
      infer_instance)
  have hp := isIso_homologyFunctor_zero_dmDegreeZeroPullback i hX hF (dmBaseDifferentials hX X.toBase)
  rw [Functor.map_comp]
  infer_instance

end HodgeAtoms
