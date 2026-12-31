module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.lift_of_small_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.lift_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.lift_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.lift_geometric_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.prestable_fibre_lci_and_finite
import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityOpenRestriction
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic

/-! # Lifting pointed genus-zero prestable curves over small extensions -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A pointed genus-zero prestable family over an Artinian local ring lifts, with its markings,
along every small extension. -/
theorem exists_pointedPrestableFamily_lift_of_smallExtension
    {B' B : CommRingCat.{u}} (φ : B' ⟶ B) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    {n : ℕ} (P : PointedPrestableFamily (Spec B) n) (hgen : GenusZero P.toBase) :
    ∃ (P' : PointedPrestableFamily (Spec B') n) (p : P.total ⟶ P'.total),
      GenusZero P'.toBase ∧ IsPullback p P.toBase P'.toBase (Spec.map φ) ∧
        ∀ j, P.marking j ≫ p = Spec.map φ ≫ P'.marking j := by
  have hlocB' : IsLocalRing B' := hφ.1
  have hlocB : IsLocalRing B := hφ.2.1
  have hArtB' : IsArtinianRing B' := hφ.2.2.1
  have hArtB : IsArtinianRing B := hφ.2.2.2.1
  let pt : Spec (CommRingCat.of (IsLocalRing.ResidueField B)) ⟶ Spec B :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))
  obtain ⟨hlci0, hdim0, hfinite0⟩ :=
    prestable_fibre_lci_and_finite (k := IsLocalRing.ResidueField B) (pullback.snd P.toBase pt)
  obtain ⟨X', f', p, hflat, hsq⟩ := exists_flat_lift_of_small_extension (B' := B') (B := B)
    φ.hom hφ P.toBase (le_of_eq hdim0) hlci0 hfinite0
  have hproper : IsProper f' := isProper_of_flat_lift_small_extension (B' := B') (B := B)
    φ.hom hφ p hsq
  have hfp : LocallyOfFinitePresentation f' := by
    have : IsLocallyNoetherian (Spec (CommRingCat.of B')) := inferInstance
    infer_instance
  obtain ⟨hPrest, hgen'⟩ := prestableFamily_and_genusZero_of_flat_lift_small_extension
    (B' := B') (B := B) φ.hom hφ p hsq hgen
  -- The markings lift inside affine opens of the smooth locus.
  have hsmoothL : P.toBase.smoothLocus = p ⁻¹ᵁ f'.smoothLocus :=
    Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (f := f') (g := Spec.map φ) (f' := P.toBase) (g' := p) hsq (Or.inl inferInstance)
  let t0 : Spec B := IsLocalRing.closedPoint B
  have hmem : ∀ j, p (P.marking j t0) ∈ f'.smoothLocus := by
    intro j
    have hx : P.marking j t0 ∈ P.toBase.smoothLocus :=
      P.range_marking_subset_smoothLocus j ⟨t0, rfl⟩
    rw [hsmoothL] at hx
    simpa using hx
  have hex : ∀ j, ∃ U : X'.Opens, IsAffine U.toScheme ∧
      p (P.marking j t0) ∈ U ∧ (U : Set X') ⊆ (f'.smoothLocus : Set X') := by
    intro j
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUl⟩ :=
      X'.isBasis_affineOpens.exists_subset_of_mem_open (hmem j) f'.smoothLocus.is_open'
    exact ⟨U, hU, hxU, hUl⟩
  choose U hUaff hxU hUsub using hex
  have hrange : ∀ j, Set.range (P.marking j ≫ p) ⊆ (U j : Set X') := by
    rintro j y ⟨t, rfl⟩
    rw [Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing B t t0]
    simpa [Scheme.Hom.comp_apply] using hxU j
  obtain ⟨s', hsec, hred, hrange', hdisj⟩ := exists_section_lifts_of_smooth_open
    (B' := B') (B := B) φ.hom hφ p hsq n P.marking P.marking_comp_toBase
    P.pairwise_disjoint_range U hUaff hrange
    (fun j => (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus f' (U j)).mpr (hUsub j))
  exact ⟨{ total := X'
           toBase := f'
           prestableFamily := hPrest
           marking := s'
           marking_comp_toBase := hsec
           pairwise_disjoint_range := hdisj
           range_marking_subset_smoothLocus := hrange' }, p, hgen', hsq, fun j => (hred j).symm⟩

end HodgeAtoms.Stack
