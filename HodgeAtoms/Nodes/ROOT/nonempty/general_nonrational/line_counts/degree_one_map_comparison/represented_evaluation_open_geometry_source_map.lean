module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

@[blueprint "represented_evaluation_open_geometry_source_map"]
theorem representedEvaluationOpenGeometrySourceMap
    {B : Scheme.{0}} {M U TStack : StackOver B}
    (j : StackOver.Hom U M) (Φ : StackOver.Hom TStack U)
    (hΦ : ∀ Q : Scheme.{0}, ((Φ.left.app ⟨op Q⟩).toFunctor).IsEquivalence)
    (hJ : representableOpenImmersion M.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left) :
    let jT : StackOver.toOver TStack ⟶ StackOver.toOver M := Φ ≫ j
    representableOpenImmersion M.X.toSchPseudofunctor TStack.X.toSchPseudofunctor jT.left ∧
      IsFlatMorphismDMStacks jT.left ∧ IsPureRelativeDimensionDMStacks jT.left 0 := by
  have hΦ' : Φ.left.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ.left).mpr hΦ
  have h := representableOpenImmersion_vcomp_of_isFiberwiseEquiv Φ.left hΦ' j.left hJ
  exact ⟨h, representableOpenImmersion_flat_pure_zero _ h⟩

end HodgeAtoms
