module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack.points_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack.etale_atlas_invariants
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Triangulated.Subcategory

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- An integral scheme `S` with a separated, quasi-compact and locally of finite type morphism to a
scheme `B` gives a whole integral closed substack of its stack over `B`, of dimension the
Krull dimension of `S`. -/
@[blueprint "generically_finite_image.chow_scheme_cover_single.scheme_whole_substack"]
theorem chowSchemeCover_single_schemeWholeSubstack {B : Scheme.{u}}
    (S : Scheme.{u}) [S.Over B] [IsIntegral S]
    (hsep : IsSeparated (S ↘ B)) (hlft : LocallyOfFiniteType (S ↘ B))
    (hqc : QuasiCompact (S ↘ B)) :
    ∃ SW : IntegralClosedSubstack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))),
      SW.W.objects.prop = ⊤ ∧ SW.dimension = topologicalKrullDim S := by
  let A := Over.mk (AlgSpace.ofScheme.map (S ↘ B))
  let X := StackOver.ofAlgSpace A
  let U : Over B := Over.mk (S ↘ B)
  have hgood := @schemeStackOver_dm_ft B U
    (by change IsSeparated (S ↘ B); exact hsep)
    (by change LocallyOfFiniteType (S ↘ B); exact hlft)
    (by change QuasiCompact (S ↘ B); exact hqc)
  have hX_sep : dmFiniteTypeProperStacks.IsSeparatedStack X := by
    simpa [X, A, U, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
      AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
  have hX_ft : dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
    simpa [X, A, U, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
      AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
  have hX_dm : IsDeligneMumford X.X := by
    simpa [X, A, U, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
      AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
  have hX_points_irr :
      @IrreducibleSpace (StackPoints X.X) (StackPoints.instTopologicalSpace X.X) := by
    change @IrreducibleSpace (StackPoints (schemeStack S))
      (StackPoints.instTopologicalSpace (schemeStack S))
    exact schemeWholeSubstack_pointsIrreducible (S := S)
  let W : ClosedSubstack X.X := ClosedSubstack.top X.X
  have hW_top : W.objects.prop = ⊤ := ClosedSubstack.top_objects_prop X.X
  have hW_closed : (W.objects : X.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    W.isClosedUnderMapObj
  have hW_irr :
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.toStack
      IrreducibleSpace (dmFiniteTypeProperStacks.points W.toStack) :=
    closedSubstackTop_pointsIrreducible hW_top hX_points_irr
  have hW_atlas :
      ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p := by
    obtain ⟨U, p, hpE, hpS⟩ := hX_dm.exists_etale_atlas
    have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack U).toSchPseudofunctor.obj T),
        W.objects.prop T ((p.app T).toFunctor.obj w) := by
      intro T w
      rw [hW_top]
      trivial
    refine ⟨U, W.lift p hmem, ?_, ?_⟩
    · exact (closedSubstackTop_repIff hW_closed hW_top
        (W.lift_comp_inclusion p hmem).symm (HoldsViaSome @Etale)).mp hpE
    · exact (closedSubstackTop_repIff hW_closed hW_top
        (W.lift_comp_inclusion p hmem).symm (HoldsViaSome @Surjective)).mp hpS
  have hW_atlases_invariants :
      ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) p →
          IsRepresentableWith (HoldsViaSome @Surjective) p →
            IsReduced U ∧ topologicalKrullDim U = topologicalKrullDim S := by
    intro U p hpE hpS
    let pX := Pseudofunctor.StrongTrans.vcomp p
      (Pseudofunctor.ObjectProperty.ι
        (W.objects : X.X.toSchPseudofunctor.ObjectProperty))
    have hpE_X : IsRepresentableWith (HoldsViaSome @Etale) pX :=
      (closedSubstackTop_repIff hW_closed hW_top rfl (HoldsViaSome @Etale)).mpr hpE
    have hpS_X : IsRepresentableWith (HoldsViaSome @Surjective) pX :=
      (closedSubstackTop_repIff hW_closed hW_top rfl (HoldsViaSome @Surjective)).mpr hpS
    change StackInGroupoids.Hom (schemeStack U) (schemeStack S) at pX
    change IsRepresentableWith (HoldsViaSome @Etale) pX at hpE_X
    change IsRepresentableWith (HoldsViaSome @Surjective) pX at hpS_X
    exact schemeWholeSubstack_etaleAtlasInvariants (S := S) U pX hpE_X hpS_X
  let SW : IntegralClosedSubstack X :=
    { isSeparated := hX_sep
      isFiniteType := hX_ft
      isDeligneMumford := hX_dm
      W := W
      irreducible := hW_irr
      etaleAtlas_exists := hW_atlas
      etaleAtlases_reduced := fun U p hpE hpS => (hW_atlases_invariants U p hpE hpS).1
      dimension := topologicalKrullDim S
      dimension_eq_atlas := fun U p hpE hpS => (hW_atlases_invariants U p hpE hpS).2 }
  exact ⟨SW, hW_top, rfl⟩

end HodgeAtoms.Stack
