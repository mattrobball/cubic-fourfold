module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalTrace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveNodalTraceBijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.StandardModel
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

/-- For a family with a section through the smooth locus the projectively normalized trace does not
depend on the projective embedding. -/
theorem IsProjectiveNodalTrace.eq_of_section    {R M M' : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (c c' : ℕ) (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    (basis' : Module.Basis (ULift.{u} (Fin (c' + 1 + 1))) R M')
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (i' : C ⟶ Proj (homogeneousSubmodule R M')) [IsClosedImmersion i']
    (hi' : i' ≫ projToSpec R M' = f)
    (τ τ' : R[f].obj ((D[C, -1]).obj ω[f]) ⟶ derivedStructureSheaf _)
    (hτ : IsProjectiveNodalTrace c basis f i hi τ)
    (hτ' : IsProjectiveNodalTrace c' basis' f i' hi' τ')
    (s : Spec (CommRingCat.of R) ⟶ C) (hsf : s ≫ f = 𝟙 _) (hsm : ∀ x, s x ∈ f.smoothLocus) :
    τ = τ' := by
  obtain ⟨ρ, hρ⟩ := exists_isSectionResidue f s hsf hsm
  have h₁ := hτ.residue c basis f i hi τ s hsf hsm ρ hρ
  have h₂ := hτ'.residue c' basis' f i' hi' τ' s hsf hsm ρ hρ
  have he := isIso_structureSheafIdentityUnit (Spec (CommRingCat.of R))
  have h₃ : R[f].map ρ ≫ τ = R[f].map ρ ≫ τ' := by
    rw [← cancel_epi ((derivedPushforwardCompIso (𝟙 _) s f hsf).hom.app _),
      ← cancel_epi (structureSheafIdentityUnit _)]
    exact h₁.trans h₂.symm
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace C := (quasiSeparated_iff_quasiSeparatedSpace f).mp inferInstance
  have hω : (ω[f] : C.Modules).IsQuasicoherent := by
    have h : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C ω[f] :=
      schemeNodalDualizingLine_isInvertible (𝟙 _) f f (Category.comp_id f)
    infer_instance
  have hq₁ := fun j => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree ω[f] hω (-1) j
  let K : Stacks.Duality.quasiCoherentDerivedCategory (Spec (CommRingCat.of R)) :=
    ⟨derivedStructureSheaf _, fun j =>
      Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree _ inferInstance 0 j⟩
  have hq₂ := fun j => Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward s K j
  obtain ⟨u, hu⟩ := (hτ.bijective c basis f i hi τ _ hq₁).2 τ'
  have hu' : R[f].map u ≫ τ = τ' := hu
  have h₄ : ρ ≫ u = ρ := by
    refine (hτ.bijective c basis f i hi τ _ hq₂).1 ?_
    change R[f].map (ρ ≫ u) ≫ τ = R[f].map ρ ≫ τ
    rw [Functor.map_comp, Category.assoc, hu', h₃]
  obtain ⟨v, rfl⟩ := (D[C, -1]).map_surjective u
  have h₅ := schemeNodalDualizingLine_end_eq_id_of_section f s hsf v
    (hρ.pullback_map_eq_id f s hsf hsm ρ v h₄)
  rw [← hu', h₅, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

end HodgeAtoms
