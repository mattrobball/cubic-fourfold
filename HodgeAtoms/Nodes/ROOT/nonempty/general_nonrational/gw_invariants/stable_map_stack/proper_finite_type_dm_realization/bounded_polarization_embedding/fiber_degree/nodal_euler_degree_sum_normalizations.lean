module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.component_normalization_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.curve_singular_locus_closed_point_detection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Normalization.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.normalization_chart
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- On a prestable curve over an algebraically closed field, the Euler-characteristic degree
of an invertible sheaf equals the sum of the degrees of its pullbacks to the normalizations
of all irreducible components. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations"]
theorem nodal_euler_degree_sum_normalizations
    (K : Type u) [Field K] [IsAlgClosed K]
    (D : Scheme.{u}) (ρ : D ⟶ Spec (.of K)) [PrestableFamily ρ]
    (L : InvertibleSheaf D) :
    letI : D.Over (Spec (.of K)) := ⟨ρ⟩
    letI : IsLocallyNoetherian (Spec (.of K)) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
    letI : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
    letI : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
    letI : IsNoetherian D := ⟨⟩
    letI : Finite (irreducibleComponents D) := finite_irreducibleComponents_of_isNoetherian
    letI : Fintype (irreducibleComponents D) := Fintype.ofFinite (irreducibleComponents D)
    L.eulerDegree K =
      ∑ v : irreducibleComponents D,
        let g := D.fromSpecResidueField v.property.1.genericPoint
        letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ ρ⟩
        ((InvertibleSheaf.pullback g.fromNormalization).obj L).eulerDegree K := by
  classical
  letI : D.Over (Spec (.of K)) := ⟨ρ⟩
  haveI : IsProper (D ↘ Spec (.of K)) := inferInstanceAs (IsProper ρ)
  haveI : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  haveI : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
  haveI : IsNoetherian D := ⟨⟩
  haveI : Finite (irreducibleComponents D) := finite_irreducibleComponents_of_isNoetherian
  letI : Fintype (irreducibleComponents D) := Fintype.ofFinite _
  have hred : IsReduced D :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := ρ)).isReduced
  let G := Limits.Sigma.desc (fun v : irreducibleComponents D =>
    D.fromSpecResidueField v.property.1.genericPoint)
  haveI : QuasiCompact G := generic_residue_field_coproduct_quasi_compact K D ρ
  haveI : QuasiSeparated G := generic_residue_field_coproduct_quasi_separated K D ρ
  let N := G.normalization
  let ν : N ⟶ D := G.fromNormalization
  haveI : IsFinite ν := by
    convert normalization_finite_at_generic_residue_field_coproduct K D ρ
  haveI : IsNoetherian N := by
    have h1 : LocallyOfFiniteType (ν ≫ ρ) := inferInstance
    exact { __ := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ ρ)
            __ := QuasiCompact.compactSpace_of_compactSpace (ν ≫ ρ) }
  letI : N.Over (Spec (.of K)) := ⟨ν ≫ ρ⟩
  haveI : ν.IsOver (Spec (.of K)) := ⟨by rfl⟩
  haveI : IsReduced D := hred
  have hpure : TauCeti.AlgebraicGeometry.PureRelativeDimension 1 ρ :=
    TauCeti.AlgebraicGeometry.PureRelativeDimension.of_syntomicOfRelativeDimension ρ
  have hpureD : TauCeti.IsPureDimensional 1 D :=
    ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field ρ).mp hpure).2
  have hle : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 ρ :=
    ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field ρ).mp hpure).1
  have hXdim : topologicalKrullDim D ≤ 1 := by
    haveI := hle
    have h : topologicalKrullDim D ≤ topologicalKrullDim (Spec (.of K)) + 1 :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE ρ
    have hSpec : topologicalKrullDim (Spec (.of K)) = 0 :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr inferInstance
    rw [hSpec] at h
    simpa using h
  have hDim : ∀ Z ∈ irreducibleComponents D, topologicalKrullDim Z = 1 := by
    intro Z hZ
    change topologicalKrullDim Z = 1
    exact (TauCeti.isPureDimensional_iff.mp hpureD) Z hZ
  have hηsmooth : ∀ v : irreducibleComponents D,
      v.property.1.genericPoint ∈ ρ.smoothLocus := by
    intro v
    have hnotclosed : ¬ IsClosed ({v.property.1.genericPoint} : Set D) := by
      intro hc
      have hv : v.1 = {v.property.1.genericPoint} := by
        have h1 := v.property.1.closure_genericPoint
          (isClosed_of_mem_irreducibleComponents _ v.property)
        rw [hc.closure_eq] at h1
        exact h1.symm
      haveI : IrreducibleSpace ({v.property.1.genericPoint} : Set D) :=
        Subtype.irreducibleSpace isIrreducible_singleton
      have h0 : topologicalKrullDim ({v.property.1.genericPoint} : Set D) = 0 :=
        TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr inferInstance
      have h1 := hDim v.1 v.property
      rw [hv, h0] at h1
      exact (by norm_num : (0 : WithBot ℕ∞) ≠ 1) h1
    rcases Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.curve_singular_locus_closed_point_detection
        K D ρ hDim v.property.1.genericPoint with hc | ⟨Z, hxZ, hmem⟩
    · exact absurd hc hnotclosed
    · exact hmem
  have hmem : ∀ v : irreducibleComponents D, v.property.1.genericPoint ∈ Set.range ν := by
    intro v
    let pt : Spec (D.residueField v.property.1.genericPoint) := IsLocalRing.closedPoint _
    refine ⟨G.toNormalization (Limits.Sigma.ι
      (fun v : irreducibleComponents D => Spec (D.residueField v.property.1.genericPoint))
      v pt), ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization,
      ← Scheme.Hom.comp_apply, Limits.Sigma.ι_comp_desc]
    exact D.fromSpecResidueField_apply _ _
  have hdom : IsSchemeTheoreticallyDominant ν := by
    rw [AlgebraicGeometry.isSchemeTheoreticallyDominant_iff_isDominant]
    refine ⟨?_⟩
    show ∀ x, x ∈ closure (Set.range ν)
    intro x
    obtain ⟨v, hv, hxv⟩ : ∃ v ∈ irreducibleComponents D, x ∈ v := by
      have hx : x ∈ ⋃₀ irreducibleComponents D := by
        rw [sUnion_irreducibleComponents]; trivial
      exact Set.mem_sUnion.mp hx
    have hη : (⟨v, hv⟩ : irreducibleComponents D).property.1.genericPoint ∈
        closure (Set.range ν) := subset_closure (hmem ⟨v, hv⟩)
    have hcl : closure ({(⟨v, hv⟩ : irreducibleComponents D).property.1.genericPoint} :
        Set D) ⊆ closure (Set.range ν) :=
      closure_minimal (Set.singleton_subset_iff.mpr hη) isClosed_closure
    rw [(⟨v, hv⟩ : irreducibleComponents D).property.1.closure_genericPoint
      (isClosed_of_mem_irreducibleComponents _ hv)] at hcl
    exact hcl hxv
  haveI : IsSchemeTheoreticallyDominant ν := hdom
  have hmod : IsModification ν := by
    refine ⟨ρ.smoothLocus, ?_, ?_, ?_⟩
    · exact ρ.dense_smoothLocus_of_perfectField
    · intro y
      -- Every point lies on a component of `N`, whose generic point maps into the smooth locus.
      have hy : ∃ Z ∈ irreducibleComponents N, y ∈ Z := by
        have hy' : y ∈ ⋃₀ irreducibleComponents N := by
          rw [sUnion_irreducibleComponents]; trivial
        exact Set.mem_sUnion.mp hy'
      obtain ⟨Z, hZ, hyZ⟩ := hy
      have hbijZ : closure (ν '' Z) ∈ irreducibleComponents D := by
        have hb := normalization_component_bijection K D ρ
        exact hb.mapsTo hZ
      let ξ : N := hZ.1.genericPoint
      have hξZ : ξ ∈ Z := by
        have h := subset_closure (Set.mem_singleton ξ)
        rwa [hZ.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)] at h
      have hνξgen : IsGenericPoint (ν ξ) (closure (ν '' Z)) := by
        have hgen : IsGenericPoint ξ (closure ({ξ} : Set N)) := isGenericPoint_closure
        rw [hZ.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)] at hgen
        exact hgen.image ν.continuous
      have hηgen : IsGenericPoint hbijZ.1.genericPoint (closure (ν '' Z)) := by
        have h := isGenericPoint_closure (x := hbijZ.1.genericPoint)
        rwa [hbijZ.1.closure_genericPoint
          (isClosed_of_mem_irreducibleComponents _ hbijZ)] at h
      have hνξ : ν ξ = hbijZ.1.genericPoint := hνξgen.eq hηgen
      have hξpre : ξ ∈ ν ⁻¹ᵁ ρ.smoothLocus := by
        rw [Scheme.Hom.mem_preimage, hνξ]
        exact hηsmooth ⟨closure (ν '' Z), hbijZ⟩
      have hcl : closure ({ξ} : Set N) ⊆
          closure ((ν ⁻¹ᵁ ρ.smoothLocus : N.Opens) : Set N) :=
        closure_minimal (Set.singleton_subset_iff.mpr (subset_closure hξpre)) isClosed_closure
      rw [hZ.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)] at hcl
      exact hcl hyZ
    · exact Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus ρ
  haveI : IsModification ν := hmod
  -- Step 1: degree is unchanged by pullback to the full normalization.
  have hdegN : L.eulerDegree K =
      ((InvertibleSheaf.pullback ν).obj L).eulerDegree K := by
    have h := FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback_of_isModification
      (k := K) ν hXdim ((InvertibleSheaf.toFixedRankOne D).obj L)
    rw [FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_toFixedRankOne_obj] at h
    have e2 : ((FiniteLocallyFreeSheaf.FixedRank.pullback ν).obj
        ((InvertibleSheaf.toFixedRankOne D).obj L)).obj.obj =
        ((InvertibleSheaf.pullback ν).obj L).obj := by
      rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        InvertibleSheaf.toFixedRankOne_obj_obj,
        InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj]
    rw [FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_def, e2] at h
    rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def]
    rw [InvertibleSheaf.eulerDegree_def] at h
    simpa using h.symm
  -- Step 2: decompose over the irreducible-component opens of `N`.
  have hbij : Set.BijOn (fun Z : Set N => closure (ν '' Z))
      (irreducibleComponents N) (irreducibleComponents D) :=
    normalization_component_bijection K D ρ
  haveI : Finite (irreducibleComponents N) := finite_irreducibleComponents_of_isNoetherian
  haveI : Fintype (irreducibleComponents N) := Fintype.ofFinite _
  let e : irreducibleComponents N ≃ irreducibleComponents D := hbij.equiv
  let U : irreducibleComponents N → N.Opens := fun Z => N.irreducibleComponentOpen Z.1
  have hstalk : ∀ x : N,
      IsDomain (N.presheaf.stalk x) ∧ IsIntegrallyClosed (N.presheaf.stalk x) := by
    have hnorm : TauCeti.AlgebraicGeometry.IsNormalScheme N :=
      generic_coproduct_normalization_isNormal D
    exact (TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk (X := N)).mp hnorm
  have hcompopen : ∀ Z : irreducibleComponents N, IsOpen Z.1 := fun Z =>
    (irreducible_component_open_integral N hstalk Z.1 Z.2).1
  have hdisjComp : Pairwise (Function.onFun Disjoint
      (fun Z : irreducibleComponents N => Z.1)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hsub : i.1 ⊆ j.1 := by
      have hdense := subset_closure_inter_of_isPreirreducible_of_isOpen
        i.2.1.2 (hcompopen j) ⟨x, hxi, hxj⟩
      exact hdense.trans
        ((isClosed_of_mem_irreducibleComponents j.1 j.2).closure_subset_iff.mpr
          Set.inter_subset_right)
    exact hij (Subtype.ext (i.2.eq_of_le j.2.1 hsub))
  have hUsub : ∀ Z : irreducibleComponents N, (U Z : Set N) ⊆ Z.1 := by
    intro Z x hx
    obtain ⟨W, hW, hxW⟩ : ∃ W ∈ irreducibleComponents N, x ∈ W := by
      have hx' : x ∈ ⋃₀ irreducibleComponents N := by
        rw [sUnion_irreducibleComponents]; trivial
      exact Set.mem_sUnion.mp hx'
    by_contra hxZ
    have hWne : W ∉ ({Z.1} : Set (Set N)) := by
      rw [Set.mem_singleton_iff]
      intro h
      exact hxZ (h ▸ hxW)
    exact hx (Set.mem_sUnion.mpr ⟨W, ⟨hW, hWne⟩, hxW⟩)
  have hcover : ⨆ Z, U Z = ⊤ := by
    apply le_antisymm le_top
    intro x _
    obtain ⟨Z, hZ, hxZ⟩ : ∃ Z ∈ irreducibleComponents N, x ∈ Z := by
      have hx' : x ∈ ⋃₀ irreducibleComponents N := by
        rw [sUnion_irreducibleComponents]; trivial
      exact Set.mem_sUnion.mp hx'
    refine (TopologicalSpace.Opens.mem_iSup).mpr ⟨⟨Z, hZ⟩, ?_⟩
    show x ∈ (⋃₀ (irreducibleComponents N \ {Z}))ᶜ
    intro hxmem
    obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hxmem
    obtain ⟨hWcomp, hWne⟩ := hW
    have hne : (⟨W, hWcomp⟩ : irreducibleComponents N) ≠ ⟨Z, hZ⟩ := by
      intro h
      apply hWne
      rw [Set.mem_singleton_iff]
      exact congrArg Subtype.val h
    exact Set.disjoint_left.mp (hdisjComp hne) hxW hxZ
  have hdisjU : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    refine disjoint_iff.mpr ?_
    apply TopologicalSpace.Opens.ext
    simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
    exact Set.disjoint_left.mp (hdisjComp hij) (hUsub i hx.1) (hUsub j hx.2)
  have hproperU : ∀ Z : irreducibleComponents N,
      IsProper ((U Z).toScheme ↘ Spec (.of K)) := by
    intro Z
    haveI : IsClosedImmersion (U Z).ι :=
      TauCeti.AlgebraicGeometry.isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top
        U hcover hdisjU Z
    haveI : IsProper (N ↘ Spec (.of K)) := inferInstanceAs (IsProper (ν ≫ ρ))
    haveI : IsProper (U Z).ι := inferInstance
    show IsProper ((U Z).ι ≫ (N ↘ Spec (.of K)))
    exact AlgebraicGeometry.IsProper.comp_iff.mpr inferInstance
  have hfinL : ∀ i < 2, ∀ Z, FiniteDimensional K
      (Scheme.Modules.Cohomology
        ((Scheme.Modules.restrictFunctor (U Z).ι).obj
          ((InvertibleSheaf.pullback ν).obj L).obj) i) := by
    intro i _ Z
    haveI := hproperU Z
    exact Scheme.Modules.finite_cohomology_of_isProper K
      ((Scheme.Modules.restrictFunctor (U Z).ι).obj
        ((InvertibleSheaf.pullback ν).obj L).obj) i
  have hfinO : ∀ i < 2, ∀ Z, FiniteDimensional K
      (Scheme.Modules.Cohomology
        ((Scheme.Modules.restrictFunctor (U Z).ι).obj
          (InvertibleSheaf.trivial N).obj) i) := by
    intro i _ Z
    haveI := hproperU Z
    exact Scheme.Modules.finite_cohomology_of_isProper K
      ((Scheme.Modules.restrictFunctor (U Z).ι).obj
        (InvertibleSheaf.trivial N).obj) i
  have hsumL := TauCeti.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_sum_clopenCover
    U K hcover hdisjU ((InvertibleSheaf.pullback ν).obj L).obj 2 hfinL
  have hsumO := TauCeti.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_sum_clopenCover
    U K hcover hdisjU (InvertibleSheaf.trivial N).obj 2 hfinO
  -- Step 3: identify each summand with the normalization of the matched component of `D`.
  have hterm : ∀ Z : irreducibleComponents N,
      Scheme.Modules.eulerCharBelow K (U Z).toScheme
          ((Scheme.Modules.restrictFunctor (U Z).ι).obj
            ((InvertibleSheaf.pullback ν).obj L).obj) 2 -
        Scheme.Modules.eulerCharBelow K (U Z).toScheme
          ((Scheme.Modules.restrictFunctor (U Z).ι).obj
            (InvertibleSheaf.trivial N).obj) 2 =
      let g := D.fromSpecResidueField (e Z).property.1.genericPoint
      letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ ρ⟩
      ((InvertibleSheaf.pullback g.fromNormalization).obj L).eulerDegree K := by
    intro Z
    obtain ⟨ψ, hψ⟩ := component_normalization_iso K D ρ (e Z).1 (e Z).2 Z.1 Z.2 rfl
    have hψ' : ψ.hom ≫ ((U Z).ι ≫ ν) =
        (D.fromSpecResidueField (e Z).property.1.genericPoint).fromNormalization := hψ
    letI : (D.fromSpecResidueField (e Z).property.1.genericPoint).normalization.Over
        (Spec (.of K)) :=
      ⟨(D.fromSpecResidueField (e Z).property.1.genericPoint).fromNormalization ≫ ρ⟩
    have hψρ : ψ.hom ≫ ((U Z).toScheme ↘ Spec (.of K)) =
        (D.fromSpecResidueField (e Z).property.1.genericPoint).normalization ↘
          Spec (.of K) := by
      change ψ.hom ≫ (U Z).ι ≫ ν ≫ ρ =
        (D.fromSpecResidueField (e Z).property.1.genericPoint).fromNormalization ≫ ρ
      simpa only [Category.assoc] using congrArg (· ≫ ρ) hψ'
    have htermZ : ((InvertibleSheaf.pullback ((U Z).ι ≫ ν)).obj L).eulerDegree K =
        ((InvertibleSheaf.pullback
          (D.fromSpecResidueField (e Z).property.1.genericPoint).fromNormalization).obj
            L).eulerDegree K := by
      calc ((InvertibleSheaf.pullback ((U Z).ι ≫ ν)).obj L).eulerDegree K
          = LineBundleClass.eulerDegree K
              (LineBundleClass.pullback ((U Z).ι ≫ ν) (LineBundleClass.mk L)) := by
            rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
        _ = LineBundleClass.eulerDegree K
              (LineBundleClass.pullback ψ.hom
                (LineBundleClass.pullback ((U Z).ι ≫ ν) (LineBundleClass.mk L))) :=
            (LineBundleClass.eulerDegree_pullback_of_isIso ψ.hom hψρ _).symm
        _ = ((InvertibleSheaf.pullback
              (D.fromSpecResidueField (e Z).property.1.genericPoint).fromNormalization).obj
                L).eulerDegree K := by
            rw [LineBundleClass.pullback_comp, hψ', LineBundleClass.pullback_mk,
              LineBundleClass.eulerDegree_mk]
    have h1 : Scheme.Modules.eulerCharBelow K (U Z).toScheme
          ((Scheme.Modules.restrictFunctor (U Z).ι).obj
            ((InvertibleSheaf.pullback ν).obj L).obj) 2 =
        Scheme.Modules.eulerCharBelow K (U Z).toScheme
          (((InvertibleSheaf.pullback ((U Z).ι ≫ ν)).obj L).obj) 2 := by
      apply Scheme.Modules.eulerCharBelow_congr
      exact (Scheme.Modules.restrictFunctorIsoPullback (U Z).ι).app _ ≪≫
        (Scheme.Modules.pullbackComp (U Z).ι ν).app _
    have h2 : Scheme.Modules.eulerCharBelow K (U Z).toScheme
          ((Scheme.Modules.restrictFunctor (U Z).ι).obj
            (InvertibleSheaf.trivial N).obj) 2 =
        Scheme.Modules.eulerCharBelow K (U Z).toScheme
          (InvertibleSheaf.trivial (U Z).toScheme).obj 2 := by
      apply Scheme.Modules.eulerCharBelow_congr
      exact (Scheme.Modules.restrictFunctorIsoPullback (U Z).ι).app _ ≪≫
        InvertibleSheaf.pullbackTrivialObjIso (U Z).ι
    rw [h1, h2, ← InvertibleSheaf.eulerDegree_def]
    exact htermZ
  refine hdegN.trans ?_
  rw [InvertibleSheaf.eulerDegree_def,
    hsumL, hsumO, ← Finset.sum_sub_distrib]
  refine Fintype.sum_equiv e _ _ ?_
  intro Z
  exact hterm Z

end HodgeAtoms
