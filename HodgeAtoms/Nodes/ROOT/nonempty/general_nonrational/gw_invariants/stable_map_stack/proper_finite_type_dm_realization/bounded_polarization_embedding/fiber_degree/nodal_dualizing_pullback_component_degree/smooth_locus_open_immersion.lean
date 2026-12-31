module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.component_normalization_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus.child2
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.CodimensionGysinRegularImmersion
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay
import StacksFrontier.AlgebraicGeometry.Curves.Models.ReducedFibreGenusEquality
import StacksFrontier.AlgebraicGeometry.Properties.Specialization
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Over the smooth locus of a prestable curve, the normalization of an irreducible component
is an open immersion: it is the isomorphism onto the part of the component that meets no other
component, followed by its inclusion. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.smooth_locus_open_immersion"]
theorem componentNormalization_isOpenImmersion_smoothLocus
    (K : Type u) [Field K] [IsAlgClosed K]
    (D : Scheme.{u}) (ρ : D ⟶ Spec (.of K)) [PrestableFamily ρ]
    (v : Set D) (hv : v ∈ irreducibleComponents D) :
    IsOpenImmersion (AlgebraicGeometry.morphismRestrict
      (D.fromSpecResidueField hv.1.genericPoint).fromNormalization
      ρ.smoothLocus) := by
  classical
  set η : D := hv.1.genericPoint with hηdef
  set g := D.fromSpecResidueField η with hgdef
  set ν := g.fromNormalization with hνdef
  set V := ρ.smoothLocus with hVdef
  haveI : IsReduced D :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := ρ)).isReduced
  haveI hDnoeth : IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian ρ
    __ := QuasiCompact.compactSpace_of_compactSpace ρ }
  have hcompfin : (irreducibleComponents D).Finite :=
    finite_irreducibleComponents_of_isNoetherian
  set others : Set (Set D) := {W ∈ irreducibleComponents D | W ≠ v} with hothersdef
  set bad : Set D := ⋃ W ∈ others, W with hbaddef
  have hothersfin : others.Finite := hcompfin.subset (fun W hW => hW.1)
  have hbadclosed : IsClosed bad :=
    hothersfin.isClosed_biUnion (fun W hW =>
      isClosed_of_mem_irreducibleComponents W hW.1)
  set Vv : D.Opens := V ⊓ ⟨badᶜ, hbadclosed.isOpen_compl⟩ with hVvdef
  have hVvle : Vv ≤ V := inf_le_left
  have hνξ : ν (genericPoint g.normalization) = η := by
    have hgen : IsGenericPoint (g.toNormalization default) Set.univ := by
      have hd := g.toNormalization.denseRange
      rw [IsGenericPoint]
      have hrange : Set.range ⇑g.toNormalization.base =
          {g.toNormalization default} := by
        ext y
        constructor
        · rintro ⟨s, rfl⟩
          rw [Set.mem_singleton_iff]
          congr 1
          exact Subsingleton.elim s default
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          exact ⟨default, hy.symm⟩
      rw [← hrange]
      exact hd.closure_range
    have h1 : g.toNormalization default = genericPoint g.normalization :=
      hgen.eq (genericPoint_spec _)
    rw [← h1, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecResidueField_apply η default
  have hrange : ∀ y : g.normalization, ν y ∈ v := by
    intro y
    have hsp : η ⤳ ν y := by
      have h1 : genericPoint g.normalization ⤳ y :=
        (genericPoint_spec _).specializes (Set.mem_univ y)
      have h2 := h1.map ν.continuous
      rwa [hνξ] at h2
    have hmem := specializes_iff_mem_closure.mp hsp
    rwa [hv.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents v hv)] at hmem
  have hpre : ν ⁻¹ᵁ Vv = ν ⁻¹ᵁ V := by
    ext y
    simp only [Scheme.Hom.mem_preimage, TopologicalSpace.Opens.mem_inf,
      SetLike.mem_coe, Set.mem_compl_iff]
    constructor
    · intro h
      exact h.1
    · intro h
      refine ⟨h, ?_⟩
      intro hybad
      obtain ⟨W, hW, hyW⟩ : ∃ W ∈ others, ν y ∈ W := by
        simpa [hbaddef] using hybad
      haveI : IsDomain (D.presheaf.stalk (ν y)) := by
        have hreg : IsRegularLocalRing (D.presheaf.stalk (ν y)) :=
          Scheme.isRegularAt_iff.mp
            (Scheme.isRegularAt_of_mem_smoothLocus ρ h)
        exact TauCeti.IsRegularLocalRing.isDomain
      have heq := Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk
        (ν y) (Z₁ := ⟨v, hv⟩) (Z₂ := ⟨W, hW.1⟩) (hrange y) hyW
      exact hW.2 (congrArg Subtype.val heq).symm
  set gall := Limits.Sigma.desc (fun W : irreducibleComponents D =>
    D.fromSpecResidueField W.property.1.genericPoint) with hgalldef
  haveI hqc : QuasiCompact gall := generic_residue_field_coproduct_quasi_compact K D ρ
  haveI hqs : QuasiSeparated gall :=
    generic_residue_field_coproduct_quasi_separated K D ρ
  set νall := gall.fromNormalization with hνalldef
  haveI hνallfin : IsFinite νall := by
    convert normalization_finite_at_generic_residue_field_coproduct K D ρ
  haveI hNallnoeth : IsNoetherian gall.normalization := by
    haveI : LocallyOfFiniteType (νall ≫ ρ) := inferInstance
    exact {
    __ := LocallyOfFiniteType.isLocallyNoetherian (νall ≫ ρ)
    __ := QuasiCompact.compactSpace_of_compactSpace (νall ≫ ρ) }
  have hb : Set.BijOn (fun Z : Set gall.normalization => closure (νall '' Z))
      (irreducibleComponents gall.normalization) (irreducibleComponents D) :=
    normalization_component_bijection K D ρ
  obtain ⟨Z, hZ, hZeq⟩ := hb.surjOn hv
  obtain ⟨ψ, hψ⟩ := component_normalization_iso K D ρ v hv Z hZ hZeq
  have hψ' : ψ.hom ≫ ((gall.normalization.irreducibleComponentOpen Z).ι ≫ νall) =
      ν := hψ
  haveI hisoall : IsIso (AlgebraicGeometry.morphismRestrict νall Vv) :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_regular_open ρ hqc hqs Vv
      (fun x hxVv => Scheme.isRegularAt_of_mem_smoothLocus ρ (hVvle hxVv))
  have hpreZ : νall ⁻¹ᵁ Vv ≤ gall.normalization.irreducibleComponentOpen Z := by
    intro y hy
    rw [Scheme.Hom.mem_preimage] at hy
    have hyV : νall y ∈ V := hVvle hy
    have hyv : νall y ∈ v := by
      have hy2 : νall y ∈ badᶜ := (TopologicalSpace.Opens.mem_inf.mp hy).2
      obtain ⟨W, hW, hyW⟩ : ∃ W ∈ irreducibleComponents D, νall y ∈ W := by
        have hx' : νall y ∈ ⋃₀ irreducibleComponents D := by
          rw [sUnion_irreducibleComponents]
          trivial
        exact Set.mem_sUnion.mp hx'
      by_cases hWv : W = v
      · rwa [hWv] at hyW
      · exact absurd (Set.mem_iUnion₂.mpr ⟨W, ⟨hW, hWv⟩, hyW⟩) hy2
    have huniq : ∀ W' ∈ irreducibleComponents gall.normalization,
        νall y ∈ closure (νall '' W') → W' = Z := by
      intro W' hW' hyW'
      have hyW'D : closure (νall '' W') ∈ irreducibleComponents D := hb.mapsTo hW'
      haveI : IsDomain (D.presheaf.stalk (νall y)) := by
        have hreg : IsRegularLocalRing (D.presheaf.stalk (νall y)) :=
          Scheme.isRegularAt_iff.mp
            (Scheme.isRegularAt_of_mem_smoothLocus ρ hyV)
        exact TauCeti.IsRegularLocalRing.isDomain
      have heq := Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk
        (νall y) (Z₁ := ⟨v, hv⟩) (Z₂ := ⟨closure (νall '' W'), hyW'D⟩) hyv hyW'
      have hclosureeq : closure (νall '' W') = v :=
        (congrArg Subtype.val heq).symm
      exact hb.injOn hW' hZ (hclosureeq.trans hZeq.symm)
    show y ∉ ⋃₀ (irreducibleComponents gall.normalization \ {Z})
    rw [Set.mem_sUnion]
    push Not
    intro W' hW' hyW'
    obtain ⟨hW'mem, hW'ne⟩ := hW'
    exact hW'ne (Set.mem_singleton_iff.mpr
      (huniq W' hW'mem (subset_closure ⟨y, hyW', rfl⟩)))
  haveI hisoι : IsIso (AlgebraicGeometry.morphismRestrict
      (gall.normalization.irreducibleComponentOpen Z).ι (νall ⁻¹ᵁ Vv)) := by
    have hsurj : Function.Surjective (AlgebraicGeometry.morphismRestrict
        (gall.normalization.irreducibleComponentOpen Z).ι (νall ⁻¹ᵁ Vv)) := by
      intro ⟨y, hy⟩
      refine ⟨Subtype.mk (Subtype.mk y (hpreZ hy)) hy, Subtype.ext ?_⟩
      exact AlgebraicGeometry.morphismRestrict_base_coe _ _ _
    exact Stacks.Chow.isIso_of_isOpenImmersion_of_surjective _ hsurj
  have hisoψ : IsIso (AlgebraicGeometry.morphismRestrict ψ.hom
      (((gall.normalization.irreducibleComponentOpen Z).ι ≫ νall) ⁻¹ᵁ Vv)) := by
    delta AlgebraicGeometry.morphismRestrict
    infer_instance
  haveI hisoνVv : IsIso (AlgebraicGeometry.morphismRestrict ν Vv) := by
    rw [← hψ', AlgebraicGeometry.morphismRestrict_comp,
      AlgebraicGeometry.morphismRestrict_comp]
    exact CategoryTheory.IsIso.comp_isIso' hisoψ
      (CategoryTheory.IsIso.comp_isIso' hisoι hisoall)
  have hfact : AlgebraicGeometry.morphismRestrict ν V =
      (g.normalization.isoOfEq (U := ν ⁻¹ᵁ Vv) (V := ν ⁻¹ᵁ V) hpre).inv ≫
        (AlgebraicGeometry.morphismRestrict ν Vv) ≫
        (D.homOfLE hVvle) := by
    rw [← cancel_mono V.ι]
    simp only [Category.assoc, AlgebraicGeometry.morphismRestrict_ι,
      Scheme.homOfLE_ι]
    rw [← Category.assoc, Scheme.isoOfEq_inv_ι]
  rw [hfact]
  infer_instance

end HodgeAtoms
