module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- An algebraic stack with a representable étale morphism to a Deligne–Mumford stack is
Deligne–Mumford: base change an étale atlas of the target and compose with an étale atlas of the
algebraic space which represents the base change. -/
@[blueprint "deligne_mumford_of_representable_etale"]
theorem isDeligneMumford_of_representableEtale {X Y : StackInGroupoids.{u}}
    (hY : IsAlgebraicStack Y) (hX : IsDeligneMumford X) (p : StackInGroupoids.Hom Y X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) : IsDeligneMumford Y := by
  obtain ⟨U, u, huE, huS⟩ := hX.exists_etale_atlas
  obtain ⟨R, -⟩ := ((isRepresentableWith_iff _).mp hp).2.2 U u
  obtain ⟨W, w, hwE, hwS⟩ := algebraicSpace_hasEtaleAtlas ⟨R.space, R.isAlgebraicSpace⟩
  have hw : ∀ P, IsRepresentableWith P w →
      IsRepresentableWith P (Pseudofunctor.StrongTrans.vcomp w R.bicategoricalEquivalence.hom) :=
    fun P => (isRepresentableWith_vcomp_equivalence_hom_iff P R.bicategoricalEquivalence w).mp
  have hfE : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u) :=
    isRepresentableEtale_twoFiberProduct_fst huE Y.isGroupoid p
  have cart : IsTwoCartesian (A := twoFibreProductStack p u) (B := Y) (C := schemeStack U) (D := X)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p u) p u :=
    ⟨stackTwoFibreProductCartesianSquare p u, rfl, HEq.rfl, HEq.rfl⟩
  have hfS : IsRepresentableWith (HoldsViaSome @Surjective)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u) :=
    isRepresentableWith_fst_of_isTwoCartesian cart huS
  exact ⟨hY, W, Pseudofunctor.StrongTrans.vcomp
    (Pseudofunctor.StrongTrans.vcomp w R.bicategoricalEquivalence.hom)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u),
    compositionRepresentableEtale _ _ (hw _ hwE) hfE,
    compositionRepresentableSurjective _ _ (hw _ hwE) (hw _ hwS) hfS⟩

end HodgeAtoms.Stack
