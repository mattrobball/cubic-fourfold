module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The transition isomorphism of a dual is the comparison of the pullback of the dual with the
dual of the pullback, followed by the inverse of the dual of the transition isomorphism. -/
theorem stackFiniteLocallyFree_trans_dual {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual M) f =
      FiniteLocallyFreeSheaf.pullbackDualIso f.base (M.pullback y) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackFiniteLocallyFree_trans M f).op).symm :=
  stackFiniteLocallyFree_trans_ofTrans _ _ (stackFiniteLocallyFree_dual_trans_id M)
    (fun f g => stackFiniteLocallyFree_dual_trans_comp M f g) f

/-- The isomorphism `(E₁ ⊗ E₂)^∨ ≅ E₁^∨ ⊗ E₂^∨` is compatible with pullback followed by
isomorphisms on the two factors. -/
theorem dualTensorIso_transition {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E₁ E₂ : FiniteLocallyFreeSheaf T} {E₁' E₂' : FiniteLocallyFreeSheaf T'}
    (d : (FiniteLocallyFreeSheaf.pullback g).obj (E₁ ⊗ E₂) ≅ E₁' ⊗ E₂')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E₁ ≅ E₁')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj E₂ ≅ E₂')
    (hd : d = stackProjectiveBundlePullbackTensorIso g E₁ E₂ ≪≫ (d₁ ⊗ᵢ d₂)) :
    (FiniteLocallyFreeSheaf.pullback g).mapIso (finiteLocallyFree_dualTensorIso E₁ E₂) ≪≫
        stackProjectiveBundlePullbackTensorIso g E₁.dual E₂.dual ≪≫
        ((FiniteLocallyFreeSheaf.pullbackDualIso g E₁ ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₁.op).symm) ⊗ᵢ
          (FiniteLocallyFreeSheaf.pullbackDualIso g E₂ ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₂.op).symm)) =
      (FiniteLocallyFreeSheaf.pullbackDualIso g (E₁ ⊗ E₂) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm) ≪≫
        finiteLocallyFree_dualTensorIso E₁' E₂' := by
  have h := dualTensorIso_pullback_square_flf g (Iso.refl (E₁ ⊗ E₂)) (Iso.refl (E₁' ⊗ E₂'))
    d d₁ d₂ (by rw [Iso.trans_refl, Functor.mapIso_refl, Iso.refl_trans]; exact hd)
  have e₁ : ∀ {S : Scheme.{u}} (W : FiniteLocallyFreeSheaf S),
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso (Iso.refl W).op).symm = Iso.refl W.dual := by
    intro S W
    apply Iso.ext
    exact CategoryTheory.Functor.map_id FiniteLocallyFreeSheaf.dualFunctor (op W)
  have h₁ := (congrArg (fun z => FiniteLocallyFreeSheaf.pullbackDualIso g (E₁ ⊗ E₂) ≪≫
    (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm ≪≫ z ≪≫
      finiteLocallyFree_dualTensorIso E₁' E₂') (e₁ (E₁' ⊗ E₂'))).symm.trans h
  have h₂ := h₁.trans (congrArg (fun z => (FiniteLocallyFreeSheaf.pullback g).mapIso
    (z ≪≫ finiteLocallyFree_dualTensorIso E₁ E₂) ≪≫ _) (e₁ (E₁ ⊗ E₂)))
  exact h₂.symm.trans (Iso.trans_assoc _ _ _).symm

/-- On a stack, the dual of the tensor product of two pulled-back finite locally free modules is
the tensor product of the pullbacks of the duals. -/
theorem stackFiniteLocallyFree_dual_tensor_pullback_carrierIso {Z X₁ X₂ : StackInGroupoids.{u}}
    (g₁ : StackInGroupoids.Hom Z X₁) (g₂ : StackInGroupoids.Hom Z X₂)
    (M : StackFiniteLocallyFreeModule X₁) (N : StackFiniteLocallyFreeModule X₂) :
    Nonempty ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback g₁ M) (stackFiniteLocallyFree_pullback g₂ N))).carrier ≅
      (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback g₁ (stackFiniteLocallyFree_dual M))
        (stackFiniteLocallyFree_pullback g₂ (stackFiniteLocallyFree_dual N))).carrier) := by
  let A := stackFiniteLocallyFree_pullback g₁ M
  let B := stackFiniteLocallyFree_pullback g₂ N
  have key : ∀ {W : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Z W)
      (Q : StackFiniteLocallyFreeModule W) {y' y : Z.toSchPseudofunctor.CoGrothendieck}
      (f : y' ⟶ y),
      stackFiniteLocallyFree_trans
          (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_dual Q)) f =
        FiniteLocallyFreeSheaf.pullbackDualIso f.base
            ((stackFiniteLocallyFree_pullback g Q).pullback y) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g Q) f).op).symm := by
    intro W g Q y' y f
    rw [stackFiniteLocallyFree_trans_pullback g (stackFiniteLocallyFree_dual Q) f,
      stackFiniteLocallyFree_trans_dual, stackFiniteLocallyFree_trans_pullback g Q f]
    rfl
  obtain ⟨e, -⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso
    (M₀ := stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor A B))
    (M₁ := stackFiniteLocallyFree_tensor
      (stackFiniteLocallyFree_pullback g₁ (stackFiniteLocallyFree_dual M))
      (stackFiniteLocallyFree_pullback g₂ (stackFiniteLocallyFree_dual N)))
    (fun y => finiteLocallyFree_dualTensorIso (A.pullback y) (B.pullback y)) (by
      intro y' y f
      rw [stackFiniteLocallyFree_trans_tensor, stackFiniteLocallyFree_trans_dual, key g₁ M f,
        key g₂ N f]
      exact dualTensorIso_transition f.base _ _ _ (stackFiniteLocallyFree_trans_tensor A B f))
  exact ⟨e⟩

end HodgeAtoms.Stack
