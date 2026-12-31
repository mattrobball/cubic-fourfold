module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_normalized_trace_exists.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace.api

public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules (derivedStructureSheaf)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- There exists a projective-space trace with the prescribed normalization. -/
@[blueprint "projective_space_normalized_trace_exists"]
theorem projectiveSpaceNormalizedTrace_exists
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let S := Spec (CommRingCat.of R)
    let A := homogeneousSubmodule R M
    let P := Proj A
    let p := projToSpec R M
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
    ∃ τ : R[p].obj W ⟶ derivedStructureSheaf S,
      IsProjectiveSpaceNormalizedTrace n b τ := by
  intro S A P p T W
  obtain ⟨τ₀, hτ₀iso, hτ₀2⟩ := projectiveSpaceTrace_exists_transport n b
  obtain ⟨d, hd⟩ := derivedSectionEvaluatesAtClass.exists_class p T n (inv τ₀)
  obtain ⟨r, hr⟩ := projectiveSpaceTopCechClass_generates n b d
  obtain ⟨ξ, hξ⟩ := derivedSectionEvaluatesAtClass.exists_section p T n
    (projectiveSpaceTopCechClass n b)
  set g : Γ(S, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv r with hg
  set OS : S.Modules := SheafOfModules.unit S.ringCatSheaf with hOS
  set σ : derivedStructureSheaf S ⟶ derivedStructureSheaf S :=
    (DerivedCategory.singleFunctor S.Modules 0).map (OS.globalSectionsSmul g) with hσ
  have hdc : d = p.appTop g • projectiveSpaceTopCechClass n b := by
    rw [hr, AlgebraicGeometry.Scheme.Modules.base_smul_cohomology,
      AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply,
      TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  have h2 : σ ≫ ξ = inv τ₀ :=
    derivedSectionEvaluatesAtClass.unique (derivedSectionEvaluatesAtClass.smul g hξ) (hdc ▸ hd)
  have h3 : σ ≫ (ξ ≫ τ₀) = 𝟙 (derivedStructureSheaf S) := by
    rw [← Category.assoc, h2, IsIso.inv_hom_id]
  have h4 : (ξ ≫ τ₀) ≫ σ = 𝟙 (derivedStructureSheaf S) := by
    obtain ⟨φ, hφ⟩ : ∃ φ : OS ⟶ OS,
        (DerivedCategory.singleFunctor S.Modules 0).map φ = ξ ≫ τ₀ :=
      (DerivedCategory.singleFunctor S.Modules 0).map_surjective _
    have hcomm : (ξ ≫ τ₀) ≫ σ = σ ≫ (ξ ≫ τ₀) := by
      rw [← hφ]
      exact ((DerivedCategory.singleFunctor S.Modules 0).map_comp _ _).symm.trans
        ((congrArg _ (Scheme.Modules.globalSectionsSmul_naturality φ g).symm).trans
          ((DerivedCategory.singleFunctor S.Modules 0).map_comp _ _))
    exact hcomm.trans h3
  have hσiso : IsIso σ := ⟨ξ ≫ τ₀, h3, h4⟩
  refine ⟨τ₀ ≫ σ, IsProjectiveSpaceNormalizedTrace.of_triple n b _ inferInstance
    (fun K hK ↦ ?_) ⟨ξ, hξ, (Category.assoc _ _ _).symm.trans h4⟩⟩
  have hfun : (fun a : K ⟶ W ↦ R[p].map a ≫ τ₀ ≫ σ) =
      ((Iso.refl (R[p].obj K)).homCongr (asIso σ)) ∘ (fun a : K ⟶ W ↦ R[p].map a ≫ τ₀) := by
    funext a
    simp [Iso.homCongr]
  rw [hfun]
  exact (Equiv.bijective _).comp (hτ₀2 K hK)

end HodgeAtoms
