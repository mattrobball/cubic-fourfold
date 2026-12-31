module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.residue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.compIsoAssoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.api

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

/-- The projectively normalized trace sends the residue class of a section to the identity. -/
theorem IsProjectiveNodalTrace.residue {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (c : ℕ) (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f) (τ : R[f].obj ((D[C, -1]).obj ω[f]) ⟶ derivedStructureSheaf _)
    (hτ : IsProjectiveNodalTrace c b f i hi τ) (s : Spec (CommRingCat.of R) ⟶ C)
    (hsf : s ≫ f = 𝟙 _) (hsm : ∀ x, s x ∈ f.smoothLocus)
    (ρ : R[s].obj (derivedStructureSheaf _) ⟶ (D[C, -1]).obj ω[f]) (hρ : IsSectionResidue f s ρ) :
    structureSheafIdentityUnit _ ≫ (derivedPushforwardCompIso (𝟙 _) s f hsf).hom.app _ ≫
      R[f].map ρ ≫ τ = 𝟙 _ := by
  obtain ⟨τP, hP, hr, hs, rank, hΩ, hD, κ, rfl, cover, tests⟩ :=
    (isProjectiveNodalTrace_iff_koszulChart c b f i hi τ).mp hτ
  have hσ : (s ≫ i) ≫ projToSpec R M = 𝟙 _ := by rw [Category.assoc, hi, hsf]
  have : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ f) := hsf ▸ inferInstance
    exact IsClosedImmersion.of_comp s f
  have h := hP.residue (c + 1) b τP (s ≫ i) hσ
    ((derivedPushforwardCompIso (s ≫ i) s i rfl).hom.app _ ≫ R[i].map ρ ≫ κ) fun x => by
      obtain ⟨A, r, a, ha, j, hj, sq, eI, eE, t, t₀, k₀, sq₀, k₁, sq₁, hreg, hord, hreg₁, h0, ht, hx⟩ :=
        exists_nodalSectionChart c b f i hi hr hs rank cover s hsf hsm x
      obtain ⟨hΩ', hD', hκ⟩ := (isNodalKoszulChart_iff c b f i hi hr hs rank κ A r a
        (j ≫ f.smoothLocus.ι) sq eE t).mp (tests A r a (j ≫ f.smoothLocus.ι) sq eI eE t hreg hord)
      obtain ⟨ℓ, hℓ, hℓt⟩ := nodalKoszulFrame_of_wedge c b f i hi hr hs rank A r a j sq eI eE t hreg
        hord t₀ ht hD'
      rw [hℓ] at hκ
      exact ⟨A, _, a, ha, k₁, sq₁, t, hreg₁, ht, IsSchemeAffineKoszulTrace.comp s i (s ≫ i) rfl _ _
        (by omega) (by omega) ρ κ A r a (j ≫ f.smoothLocus.ι) sq ℓ t t₀ hκ k₀ sq₀
        ((isSectionResidue_iff f s ρ).mp hρ _ _ j k₀ sq₀ ℓ h0 hℓt) hreg₁ k₁ sq₁, hx⟩
  have hn := (derivedPushforwardCompIso f i (projToSpec R M) hi).hom.naturality ρ
  have ha := derivedPushforwardCompIso_assoc s i (projToSpec R M) (s ≫ i) f (𝟙 _) rfl hi hsf hσ
    (derivedStructureSheaf _)
  simp only [Functor.comp_map] at hn
  rw [← h, reassoc_of% hn, reassoc_of% ha]
  simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms
