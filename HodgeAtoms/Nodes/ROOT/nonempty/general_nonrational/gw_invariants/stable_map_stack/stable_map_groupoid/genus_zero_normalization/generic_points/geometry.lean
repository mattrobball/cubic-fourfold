module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_inclusion_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_smooth_relative_dimension_one
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization_public.fromGenericPointScheme_quasiCompact

public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- The normalization of a proper reduced curve over an algebraically closed field in its scheme
of generic points is finite over the curve and noetherian. Its irreducible components are open,
integral, smooth of relative dimension one and proper over the field, and they correspond to the
irreducible components of the curve by taking closures of images. -/
@[blueprint "generic_point_normalization_geometry"]
theorem generic_point_normalization_geometry
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (ρ : D ⟶ Spec (CommRingCat.of k)) [IsReduced D] [IsProper ρ]
    (hDim : ∀ Z ∈ irreducibleComponents D, topologicalKrullDim Z = 1) :
    ∃ (_ : QuasiCompact D.fromGenericPointScheme) (_ : QuasiSeparated D.fromGenericPointScheme)
      (_ : IsNoetherian D.fromGenericPointScheme.normalization),
      IsFinite D.fromGenericPointScheme.fromNormalization ∧
      Set.BijOn (fun Z => closure (D.fromGenericPointScheme.fromNormalization '' Z))
        (irreducibleComponents D.fromGenericPointScheme.normalization)
        (irreducibleComponents D) ∧
      ∀ Z ∈ irreducibleComponents D.fromGenericPointScheme.normalization,
        (D.fromGenericPointScheme.normalization.irreducibleComponentOpen Z :
          Set D.fromGenericPointScheme.normalization) = Z ∧
        IsIntegral (D.fromGenericPointScheme.normalization.irreducibleComponentOpen Z).toScheme ∧
        SmoothOfRelativeDimension 1
          ((D.fromGenericPointScheme.normalization.irreducibleComponentOpen Z).ι ≫
            D.fromGenericPointScheme.fromNormalization ≫ ρ) ∧
        IsProper ((D.fromGenericPointScheme.normalization.irreducibleComponentOpen Z).ι ≫
            D.fromGenericPointScheme.fromNormalization ≫ ρ) := by
  let g := Sigma.desc fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint
  have hqc : QuasiCompact g := generic_residue_field_coproduct_quasi_compact k D ρ
  have hqs : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated k D ρ
  let N := g.normalization
  let ν : N ⟶ D := g.fromNormalization
  have hfin : IsFinite ν := normalization_finite_at_generic_residue_field_coproduct k D ρ
  have hN : IsNoetherian N := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ ρ)
    __ := QuasiCompact.compactSpace_of_compactSpace (ν ≫ ρ) }
  have hbij : Set.BijOn (fun Z : Set N => closure (ν '' Z))
      (irreducibleComponents N) (irreducibleComponents D) :=
    normalization_component_bijection k D ρ
  have hred : IsReduced N := by
    have : IsReduced (∐ fun Z : irreducibleComponents D =>
        Spec (D.residueField Z.property.1.genericPoint)) := by
      let fam : irreducibleComponents D → Scheme := fun Z =>
        Spec (D.residueField Z.property.1.genericPoint)
      apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := sigmaOpenCover fam)
      intro i
      rw [show (sigmaOpenCover fam).X i = fam i from rfl]
      exact (affine_isReduced_iff _).2 inferInstance
    infer_instance
  have hNoeth : IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian ρ
    __ := QuasiCompact.compactSpace_of_compactSpace ρ }
  have hqc' : QuasiCompact D.fromGenericPointScheme := fromGenericPointScheme_quasiCompact D
  have hqs' : QuasiSeparated D.fromGenericPointScheme := fromGenericPointScheme_quasiSeparated D
  obtain ⟨φ, hφ⟩ : ∃ φ : N ≅ D.fromGenericPointScheme.normalization,
      φ.hom ≫ D.fromGenericPointScheme.fromNormalization = ν := by
    obtain ⟨φ, hφ⟩ := exists_fromGenericPointScheme_normalization_iso D
    exact ⟨φ.symm, φ.inv_comp_eq.mpr hφ.symm⟩
  let N' := D.fromGenericPointScheme.normalization
  let ν' : N' ⟶ D := D.fromGenericPointScheme.fromNormalization
  have hφ' : φ.inv ≫ ν = ν' := by rw [Iso.inv_comp_eq]; exact hφ.symm
  have hfin' : IsFinite ν' := by rw [← hφ']; infer_instance
  have hN' : IsNoetherian N' := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (ν' ≫ ρ)
    __ := QuasiCompact.compactSpace_of_compactSpace (ν' ≫ ρ) }
  -- Irreducible components correspond under the homeomorphism underlying `φ`.
  let h : N' ≃ₜ N := Scheme.homeoOfIso φ.symm
  have himg {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {Z : Set X}
      (hZ : Z ∈ irreducibleComponents X) : e '' Z ∈ irreducibleComponents Y := by
    refine ⟨hZ.1.image e e.continuous.continuousOn, fun T hT hZT => ?_⟩
    have hT' : IsIrreducible (e.symm '' T) := hT.image e.symm e.symm.continuous.continuousOn
    have hsub : Z ≤ e.symm '' T := fun z hz => ⟨e z, hZT ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
    intro t ht
    exact ⟨e.symm t, hZ.2 hT' hsub ⟨t, ht, rfl⟩, e.apply_symm_apply t⟩
  refine ⟨hqc', hqs', hN', hfin', ?_, ?_⟩
  · have hpre : Set.BijOn (fun Z : Set N' => h '' Z)
        (irreducibleComponents N') (irreducibleComponents N) := by
      refine ⟨fun Z hZ => himg h hZ, fun Z _ W _ hZW => h.injective.image_injective hZW,
        fun Z hZ => ⟨h.symm '' Z, himg h.symm hZ, ?_⟩⟩
      ext z
      simp
    have hcomp : (fun Z : Set N' => closure (ν' '' Z)) =
        (fun Z : Set N => closure (ν '' Z)) ∘ fun Z : Set N' => h '' Z := by
      funext Z
      dsimp only [Function.comp_apply]
      rw [Set.image_image]
      congr 2
      funext z
      rw [← hφ']
      rfl
    rw [show (fun Z => closure (D.fromGenericPointScheme.fromNormalization '' Z)) = _ from hcomp]
    exact hbij.comp hpre
  · -- A noetherian scheme with open irreducible components is their disjoint union.
    have hcarrier {X : Scheme.{u}} [IsNoetherian X]
        (hX : ∀ Z ∈ irreducibleComponents X, IsOpen Z) {Z : Set X}
        (hZ : Z ∈ irreducibleComponents X) : (X.irreducibleComponentOpen Z : Set X) = Z := by
      change (⋃₀ (irreducibleComponents X \ {Z}))ᶜ = Z
      ext x
      constructor
      · intro hx
        by_contra hxZ
        refine hx ⟨irreducibleComponent x,
          ⟨irreducibleComponent_mem_irreducibleComponents x, fun hW => hxZ ?_⟩,
          mem_irreducibleComponent⟩
        rw [← Set.mem_singleton_iff.mp hW]
        exact mem_irreducibleComponent
      · rintro hxZ ⟨W, ⟨hW, hWZ⟩, hxW⟩
        have hsub : W ⊆ Z :=
          (subset_closure_inter_of_isPreirreducible_of_isOpen hW.1.isPreirreducible (hX Z hZ)
            ⟨x, hxW, hxZ⟩).trans
            (closure_minimal Set.inter_subset_right (isClosed_of_mem_irreducibleComponents Z hZ))
        exact hWZ (Set.mem_singleton_iff.mpr (hsub.antisymm (hW.2 hZ.1 hsub)))
    have hrange (Z : Set N) (hZ : Z ∈ irreducibleComponents N) :
        Set.range (N.irreducibleComponentι Z hZ) = Z := by
      rw [Scheme.irreducibleComponentι]
      exact (Scheme.IdealSheafData.range_subschemeι
        (I := N.irreducibleComponentIdeal Z hZ)).trans rfl
    have hopen (Z : Set N) (hZ : Z ∈ irreducibleComponents N) :
        IsOpenImmersion (N.irreducibleComponentι Z hZ) := component_inclusion_open k D ρ Z hZ
    have hopen' : ∀ Z ∈ irreducibleComponents N', IsOpen Z := by
      intro Z hZ
      have := hopen (h '' Z) (himg h hZ)
      rw [← h.isOpen_image, ← hrange (h '' Z) (himg h hZ)]
      exact (N.irreducibleComponentι _ (himg h hZ)).isOpenEmbedding.isOpen_range
    intro Z' hZ'
    have hU' : (N'.irreducibleComponentOpen Z' : Set N') = Z' := hcarrier hopen' hZ'
    let Z : Set N := h '' Z'
    have hZ : Z ∈ irreducibleComponents N := himg h hZ'
    have := hopen Z hZ
    have hr : Set.range (N.irreducibleComponentι Z hZ ≫ φ.hom) =
        Set.range (N'.irreducibleComponentOpen Z').ι := by
      rw [Scheme.Opens.range_ι, hU', Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        hrange Z hZ]
      exact h.toEquiv.symm_image_image Z'
    let a := IsOpenImmersion.isoOfRangeEq (N.irreducibleComponentι Z hZ ≫ φ.hom)
      (N'.irreducibleComponentOpen Z').ι hr
    have ha : a.hom ≫ (N'.irreducibleComponentOpen Z').ι =
        N.irreducibleComponentι Z hZ ≫ φ.hom := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have hstr : (N'.irreducibleComponentOpen Z').ι ≫ ν' ≫ ρ =
        a.inv ≫ N.irreducibleComponentι Z hZ ≫ ν ≫ ρ := by
      rw [Iso.eq_inv_comp]
      calc
        _ = (a.hom ≫ (N'.irreducibleComponentOpen Z').ι) ≫ ν' ≫ ρ := (Category.assoc _ _ _).symm
        _ = (N.irreducibleComponentι Z hZ ≫ φ.hom) ≫ ν' ≫ ρ := congrArg (· ≫ ν' ≫ ρ) ha
        _ = N.irreducibleComponentι Z hZ ≫ (φ.hom ≫ ν') ≫ ρ :=
          (Category.assoc _ _ _).trans
            (congrArg (N.irreducibleComponentι Z hZ ≫ ·) (Category.assoc _ _ _).symm)
        _ = _ := congrArg (fun m => N.irreducibleComponentι Z hZ ≫ m ≫ ρ) hφ
    have hsm : SmoothOfRelativeDimension 1 (N.irreducibleComponentι Z hZ ≫ ν ≫ ρ) :=
      normalization_component_smoothOfRelativeDimension_one k D ρ hDim Z hZ
    have hint : IsIntegral (N.irreducibleComponent Z hZ) := by
      have : IsReduced (N.irreducibleComponent Z hZ) :=
        isReduced_of_isOpenImmersion (N.irreducibleComponentι Z hZ)
      exact isIntegral_of_irreducibleSpace_of_isReduced (N.irreducibleComponent Z hZ)
    refine ⟨hU', @IsIntegral.of_isIso _ _ hint a.hom a.isIso_hom, ?_, ?_⟩
    · have hsm' : SmoothOfRelativeDimension (0 + 1)
          (a.inv ≫ N.irreducibleComponentι Z hZ ≫ ν ≫ ρ) := inferInstance
      change SmoothOfRelativeDimension 1 ((N'.irreducibleComponentOpen Z').ι ≫ ν' ≫ ρ)
      rw [hstr]
      simpa only [zero_add] using hsm'
    · change IsProper ((N'.irreducibleComponentOpen Z').ι ≫ ν' ≫ ρ)
      rw [hstr]
      infer_instance

end HodgeAtoms
