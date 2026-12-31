module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_hyperplane_cap
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.first_chern_chow_scheme
public import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.scheme_maps_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.def.chow.stack_chow_scheme
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.fundamental_class_single
public import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
public import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.no_dim
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.flat_pullback_compat
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
public import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.closed_pushforward_class
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.scheme_stack_arrows
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
public import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
public import HodgeAtoms.Nodes.change.dm_stack_toSpec_flat
public import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
public import HodgeAtoms.Nodes.def.stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneIsProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The scheme stack of `P^n`. -/
abbrev projStack (K : Type u) [CommRing K] (n : ℕ) :
    StackOver (Spec (CommRingCat.of K)) :=
  ⟨schemeStack (AlgebraicGeometry.ProjectiveSpace n K),
    schemeStackMap (AlgebraicGeometry.ProjectiveSpace.toSpec n K)⟩

theorem projStack_dm (K : Type u) [Field K] (n : ℕ) :
    IsSeparatedDMFiniteType (projStack K n) := by
  have hProper : IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec n K) := inferInstance
  have hqc : QuasiCompact (AlgebraicGeometry.ProjectiveSpace.toSpec n K) :=
    (AlgebraicGeometry.quasiCompact_iff_compactSpace
      (AlgebraicGeometry.ProjectiveSpace.toSpec n K)).mpr
      (Stacks.ProjectiveSpace.compactSpace_proj_homogeneousSubmodule K n)
  letI : IsSeparated (Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n K)).hom :=
    hProper.toIsSeparated
  letI : LocallyOfFiniteType (Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n K)).hom :=
    hProper.toLocallyOfFiniteType
  letI : QuasiCompact (Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n K)).hom := hqc
  exact schemeStackOver_dm_ft (Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n K))

/-- The twisting sheaf `O(1)` on `P^n` as an invertible sheaf. -/
abbrev projSpaceO1 (K : Type u) [Field K] (n : ℕ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (AlgebraicGeometry.ProjectiveSpace n K) :=
  ⟨AlgebraicGeometry.Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) 1,
    AlgebraicGeometry.Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
      (fun i : ULift.{u, 0} (Fin (n + 1)) =>
        (MvPolynomial.X i.down : MvPolynomial (Fin (n + 1)) K))
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule_one i.down)
      (by
        rw [eq_top_iff, ← AlgebraicGeometry.ProjectiveSpace.iSup_U (n := n) (R := K)]
        exact iSup_le fun j =>
          le_iSup (fun i : ULift.{u, 0} (Fin (n + 1)) =>
            AlgebraicGeometry.ProjectiveSpace.U n K i.down) (ULift.up j)) 1⟩

/-- The twisting sheaf `O(1)` on `P^n` as a finite locally free sheaf. -/
abbrev projSpaceO1FLF (K : Type u) [Field K] (n : ℕ) :
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (AlgebraicGeometry.ProjectiveSpace n K) :=
  (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree
    (AlgebraicGeometry.ProjectiveSpace n K)).obj
    (projSpaceO1 K n)

/-- The compatible family of scheme maps from test points of the scheme stack `P^n` to
`P^n`, namely the tautological maps. -/
def projStackStructureMaps (K : Type u) [CommRing K] (n : ℕ) :
    ∀ y : (schemeStack (AlgebraicGeometry.ProjectiveSpace n K)).toSchPseudofunctor.CoGrothendieck,
      y.base ⟶ AlgebraicGeometry.ProjectiveSpace n K :=
  fun y => y.fiber.down.as

theorem projStackStructureMaps_natural (K : Type u) [CommRing K] (n : ℕ) :
    ∀ {y' y : (schemeStack (AlgebraicGeometry.ProjectiveSpace n K)).toSchPseudofunctor.CoGrothendieck}
      (f : y' ⟶ y),
      f.base ≫ projStackStructureMaps K n y = projStackStructureMaps K n y' := by
  intro y' y f
  exact schemeStack_arrow_base f

/-- The twisting sheaf `O(1)` as a finite locally free module on the scheme stack `P^n`. -/
def stackProjSpaceO1 (K : Type u) [Field K] (n : ℕ) :
    StackFiniteLocallyFreeModule (schemeStack (AlgebraicGeometry.ProjectiveSpace n K)) :=
  stackFiniteLocallyFree_ofSchemeMaps
    (Z := schemeStack (AlgebraicGeometry.ProjectiveSpace n K))
    (projSpaceO1FLF K n) (projStackStructureMaps K n)
    (projStackStructureMaps_natural K n)

/-- The base scheme as a stack over itself, with its identity structure map. -/
def baseStack (S : Scheme) : StackOver S :=
  ⟨schemeStack S, schemeStackMap (𝟙 S)⟩

theorem baseStack_dm (K : Type u) [Field K] :
    IsSeparatedDMFiniteType (baseStack (Spec (CommRingCat.of K))) := by
  have hProper : IsProper (𝟙 (Spec (CommRingCat.of K))) := inferInstance
  letI : IsSeparated (Over.mk (𝟙 (Spec (CommRingCat.of K)))).hom :=
    hProper.toIsSeparated
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (CommRingCat.of K)))).hom :=
    hProper.toLocallyOfFiniteType
  letI : QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of K)))).hom := by
    show QuasiCompact (𝟙 (Spec (CommRingCat.of K)))
    rw [AlgebraicGeometry.quasiCompact_iff_compactSpace]
    infer_instance
  exact schemeStackOver_dm_ft (Over.mk (𝟙 (Spec (CommRingCat.of K))))

/-- The morphism from a stack over `S` to the base stack `h_S` given by its structure map. -/
def StackOver.toBaseStackHom {S : Scheme} (X : StackOver S) :
    StackOver.Hom X (baseStack S) :=
  StackOver.Hom.mk' X.toBase (fun _ _ => rfl)

/-- The product `P^n × Y` over the base field; its first projection is to `P^n` and its
second projection is to `Y`. -/
def projProduct (K : Type u) [CommRing K] (n : ℕ)
    (Y : StackOver (Spec (CommRingCat.of K))) :
    StackOver (Spec (CommRingCat.of K)) :=
  StackOver.twoFibreProduct
    (StackOver.toBaseStackHom (projStack K n))
    (StackOver.toBaseStackHom Y)

theorem projProduct_dm (K : Type u) [Field K] (n : ℕ)
    {Y : StackOver (Spec (CommRingCat.of K))} (hY : IsSeparatedDMFiniteType Y) :
    IsSeparatedDMFiniteType (projProduct K n Y) :=
  twoFibreProduct_dmFiniteType hY (baseStack_dm K) (projStack_dm K n)
    (StackOver.toBaseStackHom Y) (StackOver.toBaseStackHom (projStack K n))

theorem projStack_toBase_pure (K : Type u) [Field K] (n : ℕ) :
    IsPureRelativeDimensionDMStacks (projStack K n).toBase n := by
  have hsm : SmoothOfRelativeDimension n (AlgebraicGeometry.ProjectiveSpace.toSpec n K) :=
    HodgeAtoms.projectiveSpace_toSpec_smoothOfRelativeDimension n K
  haveI : Smooth (AlgebraicGeometry.ProjectiveSpace.toSpec n K) := hsm.smooth
  letI : PureRelativeDimension n (AlgebraicGeometry.ProjectiveSpace.toSpec n K) :=
    ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      (AlgebraicGeometry.ProjectiveSpace.toSpec n K)).mp hsm).2
  exact schemeStackMap_isPureRelativeDimensionDMStacks (φ := AlgebraicGeometry.ProjectiveSpace.toSpec n K)

theorem projProductPr_flat_pure (K : Type u) [Field K] (n : ℕ)
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y) :
    IsFlatMorphismDMStacks
        (StackOver.twoFibreProductSnd (StackOver.toBaseStackHom (projStack K n))
          (StackOver.toBaseStackHom Y)).left ∧
      IsPureRelativeDimensionDMStacks
        (StackOver.twoFibreProductSnd (StackOver.toBaseStackHom (projStack K n))
          (StackOver.toBaseStackHom Y)).left n := by
  let sq := stackTwoFibreProductCartesianSquare (projStack K n).toBase Y.toBase
  have hf : IsFlatMorphismDMStacks (projStack K n).toBase :=
    dmStack_toSpec_flat (projStack K n) (projStack_dm K n).1
  have hp : IsPureRelativeDimensionDMStacks (projStack K n).toBase n :=
    projStack_toBase_pure K n
  have hleft : (StackOver.twoFibreProductSnd (StackOver.toBaseStackHom (projStack K n))
      (StackOver.toBaseStackHom Y)).left = sq.snd := rfl
  rw [hleft]
  exact twoCartesianSquare_snd_flat_pure sq hf hp

end HodgeAtoms.Stack
