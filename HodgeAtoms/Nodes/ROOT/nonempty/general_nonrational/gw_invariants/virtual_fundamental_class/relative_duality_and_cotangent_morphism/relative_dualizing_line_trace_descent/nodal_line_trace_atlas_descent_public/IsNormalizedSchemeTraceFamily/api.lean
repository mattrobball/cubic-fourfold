module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.schemeNodalTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.open_extension.extended_trace_family
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false









-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.



open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)































/-- Normalized scheme nodal trace families exist: the scheme traces assemble into
a family normalized by base change, by the projective nodal trace and by restriction to the
affine opens of any base. This is the
second conjunct of `nodalLineTraceAtlasDescent`. -/
theorem normalizedSchemeTraceFamilyExists :
    ∃ tr : SchemeNodalTraceFamily.{u}, IsNormalizedSchemeTraceFamily tr := by
  obtain ⟨tr, _, _, _, hBC, _, _, _, hProj, _, _⟩ := schemeNodalTraceBaseChange
  let tr₀ : SchemeNodalTraceFamily.{u} := { trace := tr }
  have h0 : ∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [CompactSpace T] [CompactSpace C]
      [QuasiSeparatedSpace T] [QuasiSeparatedSpace C] [PrestableFamily p]
      (g : T' ⟶ T) (k : C' ⟶ C) (r : C' ⟶ T') (sq : IsPullback k r p g)
      [CompactSpace T'] [QuasiSeparatedSpace T'], SchemeNodalTraceBaseChangeSquare tr₀ sq := by
    intro C T C' T' p _ _ _ _ hp g k r sq _ _
    rw [SchemeNodalTraceBaseChangeSquare_def, schemeShiftedLinePullback_def]
    exact (hBC p g k r sq).2.2
  obtain ⟨tr', heq, hopen⟩ := exists_schemeNodalTraceFamily_open_extension tr₀ h0
  refine ⟨tr', ?_, ?_, fun p _ g _ _ k r sq => hopen p g k r sq⟩
  · intro C T C' T' p _ _ _ _ hp g k r sq _ _
    refine ⟨?_⟩
    rw [@heq _ _ r _ _ (PrestableFamily.of_isPullback sq), heq p]
    exact (h0 p g k r sq).eq
  · intro R M _ _ _ c basis C q _ i _ hi τ
    rw [heq q]
    exact hProj c basis q i hi τ

/-- Unfolding of `IsNormalizedSchemeTraceFamily`: the three normalization conditions. -/
theorem IsNormalizedSchemeTraceFamily_def (tr : SchemeNodalTraceFamily.{u}) :
    IsNormalizedSchemeTraceFamily tr ↔
      (∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [CompactSpace T] [CompactSpace C]
          [QuasiSeparatedSpace T] [QuasiSeparatedSpace C] [PrestableFamily p]
          (g : T' ⟶ T) (k : C' ⟶ C) (r : C' ⟶ T') (sq : IsPullback k r p g)
          [CompactSpace T'] [QuasiSeparatedSpace T'],
        SchemeNodalTraceBaseChangeSquare tr sq) ∧
      (∀ {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
          (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
          {C : Scheme.{u}} (q : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily q]
          (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
          (hi : i ≫ projToSpec R M = q)
          (τ : (Stacks.Duality.derivedPushforward q).obj
              ((DerivedCategory.singleFunctor C.Modules (-1)).obj
                (schemeNodalDualizingLine (𝟙 _) q q (Category.comp_id q))) ⟶
            Scheme.Modules.derivedStructureSheaf _),
        IsProjectiveNodalTrace c basis q i hi τ ↔ τ = tr.trace q) ∧
      (∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [PrestableFamily p] (g : T' ⟶ T)
          [IsOpenImmersion g] [IsAffine T'] (k : C' ⟶ C) (r : C' ⟶ T')
          (sq : IsPullback k r p g), SchemeNodalTraceBaseChangeSquare tr sq) := by
  exact Iff.rfl

end HodgeAtoms
