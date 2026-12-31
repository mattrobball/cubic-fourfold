module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.relative_serre_affine_canonical_bound
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step.ample_has_affine_section_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.stacks_ample_conversion

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Serre vanishing for the Stacks twist of a coherent module on a prestable family over a
Noetherian affine base: some positive twist has vanishing first cohomology. -/
theorem exists_twist_prestable_h1_vanishing
    {R : CommRingCat.{0}} [IsNoetherianRing R]
    {D : Scheme.{0}} (p : D ⟶ Spec R) [PrestableFamily p]
    (L : InvertibleSheaf D) [Stacks.Ample.IsInvertibleModule D L.obj]
    (hL : (LineBundleClass.mk L).IsAmple)
    (V : D.Modules) [V.IsQuasicoherent] [V.IsFiniteType]
    [Stacks.Root.SheafOfModules.IsCoherent V] :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      IsZero (Stacks.Hgroup D.ringCatSheaf ⊤ 1
        (Stacks.RelativeVeryAmple.tensorModules D V
          (Stacks.Ample.tensorPowModule D L.obj (n : ℤ)))) := by
  have hS : Stacks.Ample.IsAmple D L.obj := stacksIsAmple_of_tauCetiIsAmple L hL
  obtain ⟨n₁, hn₁⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
      (f := p) (F := V) (L := L.obj) (hL := hS)
  exact ⟨max n₁ 1, le_max_right _ _, fun n hn =>
    hn₁ n 1 (le_trans (le_max_left _ _) hn) (by norm_num)⟩

/-- Relative Serre generation for a finite locally free module on a prestable family over a
Noetherian affine base: some positive twist has finite-type generating sections. -/
theorem exists_twist_prestable_generation
    {R : CommRingCat.{0}} [IsNoetherianRing R]
    {D : Scheme.{0}} (p : D ⟶ Spec R) [PrestableFamily p]
    (L : InvertibleSheaf D)
    (hL : (LineBundleClass.mk L).IsAmple)
    (V : D.Modules) (hV : Scheme.Modules.isFiniteLocallyFree D V) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : (TauCeti.SheafOfModules.tensorProduct D.sheaf V
          (TauCeti.tensorPow L n).obj).GeneratingSections, G.IsFiniteType := by
  have : CompactSpace ↥D := by
    have hqc : QuasiCompact p := inferInstance
    exact ⟨by simpa using hqc.isCompact_preimage Set.univ isOpen_univ isCompact_univ⟩
  have hVq : V.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree V hV
  have hVfp : V.IsFinitePresentation := hV.2
  have hVft : V.IsFiniteType := inferInstance
  obtain ⟨n₂, hn₂⟩ := relativeSerreAffineCanonicalBound D L
    (isAmple_hasAffineSectionBasis D L hL) V
  exact ⟨max n₂ 1, le_max_right _ _, fun n hn =>
    hn₂ n (le_trans (le_max_left _ _) hn)⟩

end HodgeAtoms
