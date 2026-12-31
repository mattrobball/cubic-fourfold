module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Immersion
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import Oka.AlgebraicGeometry.ProjectiveSpace.Twist
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.Basic
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoComplete
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniDistinguishedBasis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.coherent_rank_twist.generic_iso

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- If every section in a finite family vanishes at `x`, in the sense that `x` lies outside
its nonvanishing locus, then every field-linear combination of the family also vanishes
at `x`. -/
private theorem nonvanishingLocus_combination_not_mem
    {K : Type u} [Field K] {T : Scheme.{u}} [T.Over (Spec (.of K))]
    (L : InvertibleSheaf T) {ι : Type v} [Fintype ι]
    (uu : ι → Γ(L.obj, ⊤)) (C : ι → K) (x : T)
    (hu : ∀ a, x ∉ L.obj.nonvanishingLocus (uu a)) :
    x ∉ L.obj.nonvanishingLocus (∑ a, C a • uu a) := by
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T L.obj := L.property
  intro hmem
  obtain ⟨φ⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L.obj x
  set g0 := φ 1 with hg0def
  have hg0top : Submodule.span (T.presheaf.stalk x) {g0} = ⊤ := by
    rw [Submodule.span_singleton_eq_top_iff]
    intro m
    refine ⟨φ.symm m, ?_⟩
    rw [hg0def, ← map_smul]
    simp
  have hcoord : ∀ s : Γ(L.obj, ⊤),
      L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) s =
        (φ.symm (L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) s)) • g0 := by
    intro s
    conv_rhs => rw [hg0def, ← map_smul, smul_eq_mul, mul_one, φ.apply_symm_apply]
  have hunit : ∀ s : Γ(L.obj, ⊤),
      (x ∈ L.obj.nonvanishingLocus s ↔
        IsUnit (φ.symm (L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) s))) := by
    intro s
    rw [Scheme.Modules.mem_nonvanishingLocus_iff]
    constructor
    · rintro ⟨hx, hh⟩
      have hh' : Submodule.span (T.presheaf.stalk x)
          {L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) s} = ⊤ := hh
      rw [hcoord s] at hh'
      exact (Scheme.Modules.span_smul_eq_top_iff L.obj x).mp hh' |>.1
    · intro hunit
      refine ⟨TopologicalSpace.Opens.mem_top x, ?_⟩
      rw [hcoord s]
      exact (Scheme.Modules.span_smul_eq_top_iff L.obj x).mpr ⟨hunit, hg0top⟩
  have hgerm_sum : L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
        (∑ a, C a • uu a) =
      ∑ a, (T.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
          (Scheme.Modules.baseRingToGlobalSections K T (C a))) •
        (L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (uu a)) := by
    have h1 : ∀ y : Γ(L.obj, ⊤),
        L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) y =
          L.obj.germₗ ⟨x, TopologicalSpace.Opens.mem_top x⟩ y :=
      fun y => (Scheme.Modules.germₗ_apply L.obj ⟨x, TopologicalSpace.Opens.mem_top x⟩ y).symm
    calc L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (∑ a, C a • uu a)
        = L.obj.germₗ ⟨x, TopologicalSpace.Opens.mem_top x⟩
            (∑ a, (Scheme.Modules.baseRingToGlobalSections K T (C a)) • uu a) := by
          rw [h1]
          congr 1
      _ = ∑ a, L.obj.germₗ ⟨x, TopologicalSpace.Opens.mem_top x⟩
            ((Scheme.Modules.baseRingToGlobalSections K T (C a)) • uu a) :=
          map_sum _ _ _
      _ = ∑ a, (T.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
            (Scheme.Modules.baseRingToGlobalSections K T (C a))) •
          (L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (uu a)) :=
          Finset.sum_congr rfl fun a _ => by
            rw [Scheme.Modules.germₗ_apply]
            exact AlgebraicGeometry.Scheme.Modules.germ_smul _ _ _ _ _ _
  have hcoord_sum : φ.symm (L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
        (∑ a, C a • uu a)) =
      ∑ a, (T.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
          (Scheme.Modules.baseRingToGlobalSections K T (C a))) *
        (φ.symm (L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (uu a))) := by
    rw [hgerm_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, smul_eq_mul]
  have hmemIdeal : φ.symm (L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
        (∑ a, C a • uu a)) ∈ IsLocalRing.maximalIdeal (T.presheaf.stalk x) := by
    rw [hcoord_sum]
    apply sum_mem
    intro a _
    apply Ideal.mul_mem_left
    rw [IsLocalRing.mem_maximalIdeal]
    show φ.symm (L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (uu a)) ∈
      nonunits (T.presheaf.stalk x)
    rw [mem_nonunits_iff]
    exact fun h => hu a ((hunit (uu a)).mpr h)
  have hu1 := (hunit (∑ a, C a • uu a)).mp hmem
  have hnotmem : φ.symm (L.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
      (∑ a, C a • uu a)) ∉ IsLocalRing.maximalIdeal (T.presheaf.stalk x) :=
    IsLocalRing.notMem_maximalIdeal.mpr hu1
  exact hnotmem hmemIdeal

/-- A covering family of global sections of an invertible sheaf over a field contains a
subfamily forming a basis of its span; extending that subfamily to a basis of all global
sections, both the full basis and the subfamily still cover the scheme by their
nonvanishing loci. -/
private theorem exists_basis_extend_cover_of_sections
    {K : Type u} [Field K] {T : Scheme.{u}} [T.Over (Spec (.of K))]
    (L : InvertibleSheaf T) {N : ℕ} (σ : Fin (N + 1) → Γ(L.obj, ⊤))
    [FiniteDimensional K Γ(L.obj, ⊤)]
    (hchart : ∀ x : T, ∃ i, x ∈ L.obj.nonvanishingLocus (σ i))
    (hdpos : 0 < Module.finrank K Γ(L.obj, ⊤)) :
    ∃ (rw_ : ℕ) (w : Fin rw_ → Fin (N + 1))
      (s' : Module.Basis (Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1)) K Γ(L.obj, ⊤))
      (av : Fin rw_ → Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1)),
      (∀ j, s' (av j) = σ (w j)) ∧
        LinearIndependent K (fun j => σ (w j)) ∧
        Submodule.span K (Set.range (fun j => σ (w j))) =
          Submodule.span K (Set.range σ) ∧
        (⨆ a, L.obj.nonvanishingLocus (s' a) = ⊤) ∧
        (⨆ j, L.obj.nonvanishingLocus (s' (av j)) = ⊤) := by
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T L.obj := L.property
  obtain ⟨κ, a, ha_inj, hspan_a, hLI_a⟩ := exists_linearIndependent' K σ
  haveI : Finite κ := Finite.of_injective a ha_inj
  let eκ : κ ≃ Fin (Nat.card κ) := Finite.equivFin κ
  let rw_ : ℕ := Nat.card κ
  let w : Fin rw_ → Fin (N + 1) := fun j => a (eκ.symm j)
  let τ : Fin rw_ → Γ(L.obj, ⊤) := fun j => σ (w j)
  have hτeq : τ = (σ ∘ a) ∘ eκ.symm := rfl
  have hLIτ : LinearIndependent K τ := hLI_a.comp eκ.symm eκ.symm.injective
  have hspanτ : Submodule.span K (Set.range τ) = Submodule.span K (Set.range σ) := by
    rw [hτeq, Function.Surjective.range_comp eκ.symm.surjective]
    exact hspan_a
  obtain ⟨T', bW2, hbW2⟩ := Stacks.Module.Basis.exists_sumExtend hLIτ
  haveI : Finite (Fin rw_ ⊕ T') :=
    Finite.of_equiv _ (bW2.indexEquiv (Module.finBasis K Γ(L.obj, ⊤))).symm
  haveI : Fintype (Fin rw_ ⊕ T') := Fintype.ofFinite _
  have hcard : Fintype.card (Fin rw_ ⊕ T') = (Module.finrank K Γ(L.obj, ⊤) - 1) + 1 := by
    have h2 : Module.finrank K Γ(L.obj, ⊤) = Fintype.card (Fin rw_ ⊕ T') :=
      Module.finrank_eq_card_basis bW2
    omega
  let e := Fintype.equivFinOfCardEq hcard
  let s' := bW2.reindex e
  let av : Fin rw_ → Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1) :=
    fun j => e (Sum.inl j)
  have hs'_av : ∀ j, s' (av j) = σ (w j) := by
    intro j
    show bW2.reindex e (e (Sum.inl j)) = σ (w j)
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, hbW2 j]
  -- Covers by basis sections and by subfamily sections.
  have hexp_basis : ∀ i, σ i = ∑ a, (s'.repr (σ i) a) • s' a := by
    intro i
    conv_lhs => rw [← s'.sum_repr (σ i)]
  have hcover_s' : ⨆ a, L.obj.nonvanishingLocus (s' a) = ⊤ := by
    apply top_unique
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    by_contra hcon
    push_neg at hcon
    obtain ⟨i, hi⟩ := hchart x
    rw [hexp_basis i] at hi
    exact nonvanishingLocus_combination_not_mem L s' (fun a => s'.repr (σ i) a) x hcon hi
  have hexp_sub : ∀ i, ∃ C : Fin rw_ → K, σ i = ∑ j, C j • τ j := by
    intro i
    have hmemW : σ i ∈ Submodule.span K (Set.range τ) := by
      rw [hspanτ]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmemW
    exact ⟨c, hc.symm⟩
  have hcover_sub : ⨆ j, L.obj.nonvanishingLocus (s' (av j)) = ⊤ := by
    apply top_unique
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    by_contra hcon
    push_neg at hcon
    obtain ⟨i, hi⟩ := hchart x
    obtain ⟨C, hC⟩ := hexp_sub i
    rw [hC] at hi
    have h2 : (∑ j, C j • τ j) = ∑ j, C j • s' (av j) :=
      Finset.sum_congr rfl fun j _ => by have hτj : τ j = σ (w j) := rfl; rw [hτj, hs'_av j]
    rw [h2] at hi
    exact nonvanishingLocus_combination_not_mem L (fun j => s' (av j)) C x hcon hi
  exact ⟨rw_, w, s', av, hs'_av, hLIτ, hspanτ, hcover_s', hcover_sub⟩


/-- The homogeneous coordinate sections of `𝒪(1)` on projective space over a field pull back
along any morphism `g` to sections of a sheaf isomorphic to the pullback, and the
nonvanishing locus of each pulled-back coordinate is the preimage of the standard open. -/
private theorem exists_pullback_coordinate_sections
    {K : Type u} [Field K] {T : Scheme.{u}} [T.Over (Spec (.of K))] {N : ℕ}
    (L : InvertibleSheaf T)
    (g : T ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (e : L.obj ≅ (Scheme.Modules.pullback g).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)) :
    ∃ σ : Fin (N + 1) → Γ(L.obj, ⊤),
      (∀ i, σ i = e.inv.app ⊤ (g.pullbackSectionsLE
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (n := (1 : ℤ))
          (j := 1) rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩))) ∧
      (∀ i, L.obj.nonvanishingLocus (σ i) =
        g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
          (MvPolynomial.X i)) := by
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T L.obj := L.property
  have htop : (⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
      (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin (N + 1)) K).le
  have hcover' : (⨆ j : ULift (Fin (N + 1)),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
        (MvPolynomial.X j.down)) = ⊤ := by
    rw [iSup_ulift]
    exact htop
  haveI := Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun j : ULift (Fin (N + 1)) ↦ MvPolynomial.X j.down)
    (fun j ↦ MvPolynomial.X_mem_homogeneousSubmodule j.down) hcover' (1 : ℤ)
  refine ⟨fun i => e.inv.app ⊤ (g.pullbackSectionsLE
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ⊤ ⊤ (by simp)
      (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (n := (1 : ℤ))
        (j := 1) rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩)),
    fun i => rfl, fun i => ?_⟩
  have hcoord_locus :
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1).nonvanishingLocus
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (n := (1 : ℤ))
          (j := 1) rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩) =
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
          (MvPolynomial.X i) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift (Fin (N + 1)) ↦ MvPolynomial.X j.down)
      (fun j ↦ MvPolynomial.X_mem_homogeneousSubmodule j.down) hcover' 1
      ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩
  have hlocus_pb :
      ((Scheme.Modules.pullback g).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)).nonvanishingLocus
        (g.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (n := (1 : ℤ))
            (j := 1) rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩)) =
        g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
          (MvPolynomial.X i) := by
    have hpb := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE g (by simp :
        (⊤ : T.Opens) ≤ g ⁻¹ᵁ (⊤ : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).Opens))
      (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (n := (1 : ℤ))
        (j := 1) rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩)
    rw [hcoord_locus] at hpb
    simpa only [top_inf_eq] using hpb
  have h2 := Scheme.Modules.nonvanishingLocus_hom_app e.symm
    (g.pullbackSectionsLE
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ⊤ ⊤ (by simp)
      (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (n := (1 : ℤ))
        (j := 1) rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩))
  rw [hlocus_pb] at h2
  exact h2

/-- A generating family of sections of an invertible sheaf on a proper scheme over a field,
whose ratios generate the rings of functions on a covering family of affine charts, defines a
closed immersion into projective space over the field transported from the ULift-indexed
projective map along the rename equivalence, and the pulled-back charts are the nonvanishing
loci of the sections with the usual coordinate-ratio formula. -/
private theorem projectiveMap_transport_chart_formula
    {K : Type u} [Field K] {T : Scheme.{u}} [T.Over (Spec (.of K))]
    (L : InvertibleSheaf T) (c : K →+* Γ(T, ⊤))
    (hc_eq : c = ((Scheme.ΓSpecIso (.of K)).inv ≫ (T ↘ Spec (.of K)).appTop).hom)
    (hc : IsProper (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)))
    {n : ℕ} (t : Fin (n + 1) → Γ(L.obj, ⊤))
    (ht : ⨆ i, L.obj.nonvanishingLocus (t i) = ⊤)
    {J : Type*} (v : J → ULift.{u} (Fin (n + 1)))
    (hv : ⨆ j, L.obj.nonvanishingLocus
      ((fun i : ULift.{u} (Fin (n + 1)) => t i.down) (v j)) = ⊤)
    (ha : ∀ j, IsAffineOpen (L.obj.nonvanishingLocus
      ((fun i : ULift.{u} (Fin (n + 1)) => t i.down) (v j))))
    (hs : ∀ j, Function.Surjective
      (L.coordinateRingHom (fun i : ULift.{u} (Fin (n + 1)) => t i.down) c (v j))) :
    ∃ j : T ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K),
      IsClosedImmersion j ∧
      j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) =
        T ↘ Spec (.of K) ∧
      (∀ i, j ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n K i =
        L.obj.nonvanishingLocus (t i)) ∧
      ∀ (i a : Fin (n + 1)),
        L.obj.presheaf.map (j ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n K i).leTop.op (t a) =
          j.app (AlgebraicGeometry.ProjectiveSpace.U n K i)
              (AlgebraicGeometry.ProjectiveSpace.xDiv (R := K) i a) •
            L.obj.presheaf.map (j ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n K i).leTop.op
              (t i) := by
  classical
  let sU : ULift (Fin (n + 1)) → Γ(L.obj, ⊤) := fun i ↦ t i.down
  have hcoverU : ⨆ i, L.obj.nonvanishingLocus (sU i) = ⊤ := by
    rw [iSup_ulift]
    exact ht
  let g : T ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) :=
    L.projectiveMap sU c hcoverU
  haveI : IsImmersion g :=
    InvertibleSheaf.isImmersion_projectiveMap_of_surjective L sU c hcoverU v hv ha hs
  haveI := hc
  have hclosed_g : IsClosedImmersion g :=
    InvertibleSheaf.isClosedImmersion_projectiveMap L sU c hcoverU
  let F : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K :=
    { toRingHom := (MvPolynomial.rename ULift.up).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  let G : MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K :=
    { toRingHom := (MvPolynomial.rename ULift.down).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  have hupdown : (ULift.up ∘ ULift.down :
      ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (n + 1))) = id :=
    funext fun ⟨a⟩ ↦ rfl
  have hdownup : (ULift.down ∘ ULift.up : Fin (n + 1) → Fin (n + 1)) = id :=
    funext fun a ↦ rfl
  have hFG : Function.RightInverse G F := by
    intro x
    show MvPolynomial.rename ULift.up (MvPolynomial.rename ULift.down x) = x
    rw [MvPolynomial.rename_rename, hupdown]
    simp
  have hGF : Function.LeftInverse G F := by
    intro x
    show MvPolynomial.rename ULift.down (MvPolynomial.rename ULift.up x) = x
    rw [MvPolynomial.rename_rename, hdownup]
    simp
  let hF : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)).map F :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective F hFG.surjective
  let p : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := Proj.map F hF
  have hpiso : IsIso p := by
    have h := (Proj.mapIso F G hFG hGF).isIso_hom
    rw [Proj.mapIso_hom] at h
    exact h
  let j' : T ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := g ≫ p
  have hFX : ∀ i : Fin (n + 1),
      F (MvPolynomial.X i) = MvPolynomial.X (ULift.up i) := by
    intro i
    show MvPolynomial.rename ULift.up (MvPolynomial.X i) = _
    rw [MvPolynomial.rename_X]
  have hp_pre : ∀ i : Fin (n + 1),
      p ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n K i =
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K)
          (MvPolynomial.X (ULift.up i)) := by
    intro i
    show p ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) = _
    rw [show p = Proj.map F hF from rfl, Proj.map_preimage_basicOpen, hFX]
  have hpre : ∀ i : Fin (n + 1),
      j' ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n K i =
        L.obj.nonvanishingLocus (t i) := by
    intro i
    show (g ≫ p) ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n K i = _
    rw [Scheme.Hom.comp_preimage, hp_pre,
      L.projectiveMap_preimage_basicOpen sU c hcoverU]
  have hclosed : IsClosedImmersion j' := by
    haveI := hclosed_g
    haveI := hpiso
    infer_instance
  have hR : ∀ r : K, F.gradedZeroRingHom (algebraMap K
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K 0) r) =
        algebraMap K (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K 0) r := by
    intro r
    apply Subtype.ext
    simp only [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
      MvPolynomial.algebraMap_eq]
    show MvPolynomial.rename ULift.up (MvPolynomial.C r) = MvPolynomial.C r
    rw [MvPolynomial.rename_C]
  have h1 : p ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) :=
    Proj.map_toSpecCoeff _ F hF hR
  have h2 : g ≫ Proj.toSpecCoeff
      (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) = T ↘ Spec (.of K) := by
    have h2' := L.projectiveMap_appTop_toSpecCoeff sU hcoverU (T ↘ Spec (.of K))
    rw [← hc_eq] at h2'
    exact h2'
  have hstruct : j' ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) =
      T ↘ Spec (.of K) := by
    show (g ≫ p) ≫ _ = _
    rw [Category.assoc, h1, h2]
  refine ⟨j', hclosed, hstruct, hpre, fun i a => ?_⟩
  have h := L.projectiveMap_app_awayToSection_smul sU c hcoverU (ULift.up i) (ULift.up a)
  have happ : j'.app (AlgebraicGeometry.ProjectiveSpace.U n K i)
        (AlgebraicGeometry.ProjectiveSpace.xDiv (R := K) i a) =
      g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
          (ULift (Fin (n + 1))) K)
          (F (MvPolynomial.X i)))
        (Proj.awayToSection _ _
          (HomogeneousLocalization.Away.map F (MvPolynomial.X i)
            (MvPolynomial.awayXDiv K i a))) := by
    have h3 := ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE F hF
      (s := MvPolynomial.X i) (MvPolynomial.X_mem_homogeneousSubmodule_one i))
      (MvPolynomial.awayXDiv K i a)
    have happ1 : p.app (AlgebraicGeometry.ProjectiveSpace.U n K i)
          (AlgebraicGeometry.ProjectiveSpace.xDiv (R := K) i a) =
        Proj.awayToSection _ _ (HomogeneousLocalization.Away.map F (MvPolynomial.X i)
          (MvPolynomial.awayXDiv K i a)) := h3
    show (g ≫ p).app _ _ = _
    rw [Scheme.Hom.comp_app]
    show g.app _ (p.app _ _) = _
    rw [happ1]
    rfl
  have key2gen : ∀ (t : MvPolynomial (ULift.{u} (Fin (n + 1))) K)
      (ht : t = F (MvPolynomial.X i))
      (w : HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) t)
      (hw : HomogeneousLocalization.val w =
        Localization.mk (MvPolynomial.X (ULift.up a)) ⟨t ^ 1, by simp⟩),
      cast (congrArg (fun U : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule
          (ULift.{u} (Fin (n + 1))) K)).Opens ↦ (Γ(T, g ⁻¹ᵁ U) : Type _))
        (congrArg (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
          (ULift.{u} (Fin (n + 1))) K)) ht))
        (g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (n + 1))) K) t)
          (Proj.awayToSection _ t w)) =
      g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
          (ULift.{u} (Fin (n + 1))) K)
          (F (MvPolynomial.X i)))
        (Proj.awayToSection _ _
          (HomogeneousLocalization.Away.map F (MvPolynomial.X i)
            (MvPolynomial.awayXDiv K i a))) := by
    intro t ht w hw
    subst ht
    show g.app _ (Proj.awayToSection _ _ w) = _
    congr 2
    apply HomogeneousLocalization.val_injective
    rw [hw, HomogeneousLocalization.Away.val_map, MvPolynomial.val_awayXDiv]
    have hFX' : ∀ j : Fin (n + 1), F.toRingHom (MvPolynomial.X j) =
        MvPolynomial.X (ULift.up j) := fun j ↦ hFX j
    simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
      Localization.mk_eq_mk', hFX, hFX', map_pow]
    rfl
  have key2 : cast (congrArg (fun U : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule
          (ULift.{u} (Fin (n + 1))) K)).Opens ↦ (Γ(T, g ⁻¹ᵁ U) : Type _))
        (congrArg (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
          (ULift.{u} (Fin (n + 1))) K)) (hFX i).symm))
      (g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
          (ULift.{u} (Fin (n + 1))) K)
          (MvPolynomial.X (ULift.up i)))
        (Proj.awayToSection _ _
          (TauCeti.MvPolynomial.awayXRatio (ULift.up i) (ULift.up a)))) =
    g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
        (ULift.{u} (Fin (n + 1))) K)
        (F (MvPolynomial.X i)))
      (Proj.awayToSection _ _
        (HomogeneousLocalization.Away.map F (MvPolynomial.X i)
          (MvPolynomial.awayXDiv K i a))) :=
    key2gen _ (hFX i).symm _ (by
      rw [TauCeti.MvPolynomial.awayXRatio_def, HomogeneousLocalization.Away.val_mk])
  have hopeneq : g ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K)
        (MvPolynomial.X (ULift.up i)) =
      j' ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n K i := by
    rw [L.projectiveMap_preimage_basicOpen sU c hcoverU, hpre i]
  have h4gen : ∀ (U : T.Opens)
      (hU : g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule
          (ULift.{u} (Fin (n + 1))) K)
          (MvPolynomial.X (ULift.up i)) = U),
      L.obj.presheaf.map U.leTop.op (t a) =
      (cast (congrArg (fun V : T.Opens ↦ (Γ(T, V) : Type _)) hU)
        (g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (n + 1))) K)
            (MvPolynomial.X (ULift.up i)))
          (Proj.awayToSection _ _
            (TauCeti.MvPolynomial.awayXRatio (ULift.up i) (ULift.up a))))) •
      L.obj.presheaf.map U.leTop.op (t i) := by
    intro U hU
    subst hU
    exact h.symm
  have h4 : L.obj.presheaf.map
        (j' ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n K i).leTop.op (t a) =
      (cast (congrArg (fun U : T.Opens ↦ (Γ(T, U) : Type _)) hopeneq)
        (g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (n + 1))) K)
            (MvPolynomial.X (ULift.up i)))
          (Proj.awayToSection _ _
            (TauCeti.MvPolynomial.awayXRatio (ULift.up i) (ULift.up a))))) •
      L.obj.presheaf.map
        (j' ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n K i).leTop.op (t i) :=
    h4gen _ hopeneq
  rw [happ, ← key2]
  exact h4

/-- The base change to a field `K` of a closed subscheme of `ℙ^N_R` inherits a very ample
invertible sheaf from `𝒪(1)` whenever the base-changed scheme is nonempty. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample"]
theorem closedImmersion_proj_baseChange_isVeryAmple
    {R K : Type u} [CommRing R] [Field K]
    (t : Spec (.of K) ⟶ Spec (.of R)) (N : ℕ)
    {Y T : Scheme.{u}} [Y.Over (Spec (.of R))] [T.Over (Spec (.of K))] [Nonempty T]
    (i : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    [IsClosedImmersion i]
    (hi : i ≫ Proj.projToSpec (Fin (N + 1)) R = Y ↘ Spec (.of R))
    (p : T ⟶ Y)
    (hp : IsPullback p (T ↘ Spec (.of K)) (Y ↘ Spec (.of R)) t)
    (L : InvertibleSheaf T)
    (hL : Nonempty (L.obj ≅ (Scheme.Modules.pullback (p ≫ i)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) 1))) :
    IsVeryAmple K T L := by
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T L.obj := L.property
  obtain ⟨ψ, hψ⟩ := AlgebraicGeometry.Spec.map_surjective t
  letI : Algebra R K := ψ.hom.toAlgebra
  have ht : t = Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [← hψ]
    congr 1
  obtain ⟨j0, hj0closed, hj0fst, hj0snd, ⟨eL⟩⟩ :=
    closedImmersion_proj_baseChange_factor t ht N i hi p hp L hL
  haveI : IsClosedImmersion j0 := hj0closed
  haveI : IsProper (Proj.projToSpec (Fin (N + 1)) K) := by
    have h := Stacks.ProjectiveCohomology.isProper_projModelToSpec K N
    rwa [Stacks.ProjectiveCohomology.projModelToSpec_eq] at h
  haveI : IsProper (T ↘ Spec (.of K)) := by
    rw [← hj0fst]
    infer_instance
  obtain ⟨σ, hσ, hnvσ⟩ := exists_pullback_coordinate_sections L j0 eL
  have htopK : (⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
      (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin (N + 1)) K).le
  have hchart : ∀ x : T, ∃ i, x ∈ L.obj.nonvanishingLocus (σ i) := by
    intro x
    have hx : j0 x ∈ (⊤ : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).Opens) :=
      TopologicalSpace.Opens.mem_top _
    rw [← htopK] at hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, by rw [hnvσ i]; exact hi⟩
  have hcoverσ : ⨆ i, L.obj.nonvanishingLocus (σ i) = ⊤ := by
    apply top_unique
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact hchart x
  haveI : FiniteDimensional K Γ(L.obj, ⊤) := by
    haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L.obj 1 := by
      obtain ⟨q, hq⟩ := TauCeti.SheafOfModules.IsInvertible.exists_isInvertible (M := L.obj)
      refine ⟨q, hq.isLocallyFreeData, fun i => ?_⟩
      haveI := hq.basisNonempty i
      haveI := hq.basisSubsingleton i
      haveI : Unique (q.generators i).I :=
        { default := Classical.arbitrary _, uniq := fun j => Subsingleton.elim j _ }
      exact ⟨Equiv.ofUnique _ _⟩
    haveI : Stacks.Ample.IsInvertibleModule T L.obj :=
      (Stacks.InvertibleRankOneScheme.isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one
        T L.obj).mpr inferInstance
    have h := Stacks.AlgebraicGeometry.moduleFinite_sections_of_isProper (T ↘ Spec (.of K)) L.obj
    convert h using 1
    show Module.compHom Γ(L.obj, ⊤) (Scheme.Modules.baseRingToGlobalSections K T) =
      Module.compHom Γ(L.obj, ⊤) (Stacks.AlgebraicGeometry.baseRingMap (T ↘ Spec (.of K)))
    congr 1
    ext r
    simp [Stacks.AlgebraicGeometry.baseRingMap]
  obtain ⟨x0⟩ := (inferInstance : Nonempty T)
  obtain ⟨i0, hi0⟩ := hchart x0
  have hσne : σ i0 ≠ 0 := by
    intro hh
    rw [hh, Scheme.Modules.nonvanishingLocus_zero] at hi0
    simp at hi0
  have hdpos : 0 < Module.finrank K Γ(L.obj, ⊤) := by
    by_contra hcon
    have h0 : Module.finrank K Γ(L.obj, ⊤) = 0 := by omega
    exact hσne ((finrank_zero_iff_forall_zero.mp h0) (σ i0))
  obtain ⟨rw_, w, s', av, hs'_av, _hLI, _hspan, hcover_s', hcover_sub⟩ :=
    exists_basis_extend_cover_of_sections L σ hchart hdpos
  have hexp_basis : ∀ i, σ i = ∑ a : Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1),
      (s'.repr (σ i) a) • s' a := by
    intro i
    conv_lhs => rw [← s'.sum_repr (σ i)]
  let c : K →+* Γ(T, ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (T ↘ Spec (.of K)).appTop).hom
  let sU : ULift (Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1)) → Γ(L.obj, ⊤) :=
    fun i => s' i.down
  have hcoverU : (⨆ i, L.obj.nonvanishingLocus (sU i)) = ⊤ := by
    have h0 : (⨆ i : ULift (Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1)),
        L.obj.nonvanishingLocus (s' i.down)) = ⊤ := by
      rw [iSup_ulift]
      exact hcover_s'
    exact h0
  have hcoord_surj : ∀ j : Fin rw_,
      Function.Surjective (L.coordinateRingHom sU c (ULift.up (av j))) := by
    intro j
    have hUeq : L.obj.nonvanishingLocus (sU (ULift.up (av j))) =
        j0 ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
          (MvPolynomial.X (w j)) := by
      show L.obj.nonvanishingLocus (s' (av j)) = _
      rw [hs'_av j]
      exact hnvσ (w j)
    have hUeqσ : L.obj.nonvanishingLocus (σ (w j)) =
        L.obj.nonvanishingLocus (sU (ULift.up (av j))) :=
      (hnvσ (w j)).trans hUeq.symm
    let Φ : HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (MvPolynomial.X (w j)) →+*
        Γ(T, L.obj.nonvanishingLocus (sU (ULift.up (av j)))) :=
      (j0.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
          (MvPolynomial.X (w j))) (L.obj.nonvanishingLocus (sU (ULift.up (av j))))
          (le_of_eq hUeq)).hom.comp
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
          (MvPolynomial.X (w j))).hom
    let f : Fin (N + 1) → Γ(T, L.obj.nonvanishingLocus (sU (ULift.up (av j)))) :=
      fun m => Φ (TauCeti.MvPolynomial.awayXRatio (w j) m)
    have happLE : Function.Surjective
        (j0.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
            (MvPolynomial.X (w j))) (L.obj.nonvanishingLocus (sU (ULift.up (av j))))
            (le_of_eq hUeq)).hom := by
      intro g0
      have hbij : Function.Bijective
          (T.presheaf.map (homOfLE (le_of_eq hUeq)).op) := by
        rw [Subsingleton.elim (homOfLE (le_of_eq hUeq)) (eqToHom hUeq)]
        exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
      obtain ⟨g1, hg1⟩ := hbij.2 g0
      obtain ⟨s0, hs0⟩ := Scheme.Hom.app_surjective j0 _
        (Proj.isAffineOpen_basicOpen_X K (w j)) g1
      refine ⟨s0, ?_⟩
      show T.presheaf.map (homOfLE (le_of_eq hUeq)).op (j0.app _ s0) = g0
      rw [hs0]
      exact hg1
    have haway : Function.Surjective (Proj.awayToSection
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
        (MvPolynomial.X (w j))).hom := by
      haveI : IsIso (Proj.awayToSection
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (MvPolynomial.X (w j))) := by
        rw [← Proj.basicOpenIsoAway_hom _ _ (MvPolynomial.X_mem_homogeneousSubmodule (w j))
          one_pos]
        infer_instance
      exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance |>.2
    have hΦsurj : Function.Surjective Φ := happLE.comp haway
    have hΦconst : ∀ a : K,
        Φ (algebraMap K (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (MvPolynomial.X (w j))) a) =
          ((T.presheaf.map (homOfLE le_top).op).hom.comp c) a := by
      intro a
      show (j0.appLE _ _ _).hom ((Proj.awayToSection _ _).hom
          (algebraMap K (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (MvPolynomial.X (w j))) a)) = _
      rw [← Proj.toSpecCoeff_appLE_basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
        (MvPolynomial.X_mem_homogeneousSubmodule (w j)) one_pos a]
      have hcomp : j0 ≫ Proj.toSpecCoeff
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) = T ↘ Spec (.of K) := by
        rw [Proj.toSpecCoeff_def]
        exact hj0fst
      have key : ((j0 ≫ Proj.toSpecCoeff
            (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).appLE ⊤
          (L.obj.nonvanishingLocus (sU (ULift.up (av j)))) le_top)
          ((Scheme.ΓSpecIso (.of K)).inv a) =
          ((T.presheaf.map (homOfLE le_top).op).hom.comp c) a := by
        rw [hcomp]
        rfl
      have key2 : ((Proj.toSpecCoeff
            (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).appLE ⊤
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
              (MvPolynomial.X (w j))) le_top ≫
          j0.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
            (MvPolynomial.X (w j))) (L.obj.nonvanishingLocus (sU (ULift.up (av j))))
            (le_of_eq hUeq)) ((Scheme.ΓSpecIso (.of K)).inv a) =
          ((T.presheaf.map (homOfLE le_top).op).hom.comp c) a := by
        have hcc := Scheme.Hom.appLE_comp_appLE j0
          (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) ⊤
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
            (MvPolynomial.X (w j))) (L.obj.nonvanishingLocus (sU (ULift.up (av j))))
          le_top (le_of_eq hUeq)
        rw [hcc]
        exact key
      exact key2
    have hΦsurjτ : Function.Surjective
        (MvPolynomial.eval₂Hom ((T.presheaf.map (homOfLE le_top).op).hom.comp c) f) := by
      intro g0
      obtain ⟨y, hy⟩ := hΦsurj g0
      have hyadj : y ∈ Algebra.adjoin K
          (Set.range (TauCeti.MvPolynomial.awayXRatio (w j))) := by
        rw [TauCeti.MvPolynomial.adjoin_range_awayXRatio]
        trivial
      have hgen : ∀ y ∈ Algebra.adjoin K
            (Set.range (TauCeti.MvPolynomial.awayXRatio (w j))),
          Φ y ∈ Set.range (MvPolynomial.eval₂Hom
            ((T.presheaf.map (homOfLE le_top).op).hom.comp c) f) := by
        intro y hy
        induction hy using Algebra.adjoin_induction with
        | mem y hy =>
          obtain ⟨m, rfl⟩ := hy
          exact ⟨MvPolynomial.X m, by simp [f]⟩
        | algebraMap a =>
          exact ⟨MvPolynomial.C a, by simp [hΦconst a]⟩
        | add y₁ y₂ _ _ ih₁ ih₂ =>
          obtain ⟨p₁, hp₁⟩ := ih₁
          obtain ⟨p₂, hp₂⟩ := ih₂
          exact ⟨p₁ + p₂, by rw [map_add, map_add, hp₁, hp₂]⟩
        | mul y₁ y₂ _ _ ih₁ ih₂ =>
          obtain ⟨p₁, hp₁⟩ := ih₁
          obtain ⟨p₂, hp₂⟩ := ih₂
          exact ⟨p₁ * p₂, by rw [map_mul, map_mul, hp₁, hp₂]⟩
      obtain ⟨p', hp'⟩ := hgen y hyadj
      exact ⟨p', hp'.trans hy⟩
    have hAwayCoord : ∀ (i m : Fin (N + 1)),
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
            (MvPolynomial.X i)).hom (TauCeti.MvPolynomial.awayXRatio i m) •
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
            (n := (1 : ℤ)) (j := 1) rfl
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
              (MvPolynomial.X i)) ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩) =
          Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
            (n := (1 : ℤ)) (j := 1) rfl
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
              (MvPolynomial.X i)) ⟨MvPolynomial.X m, MvPolynomial.X_mem_homogeneousSubmodule m⟩ := by
      intro i m
      rw [Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one (hU := le_rfl),
        TauCeti.MvPolynomial.awayXRatio_def]
      exact (Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1
        ⟨MvPolynomial.X m, MvPolynomial.X_mem_homogeneousSubmodule m⟩
        (MvPolynomial.X_mem_homogeneousSubmodule i)).symm
    have hmapσ : ∀ k, L.obj.presheaf.map (homOfLE le_top).op (σ k) =
        eL.inv.app _ (j0.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
            (MvPolynomial.X (w j)))
          (L.obj.nonvanishingLocus (sU (ULift.up (av j)))) (le_of_eq hUeq)
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
            (n := (1 : ℤ)) (j := 1) rfl
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
              (MvPolynomial.X (w j)))
            ⟨MvPolynomial.X k, MvPolynomial.X_mem_homogeneousSubmodule k⟩)) := by
      intro k
      calc L.obj.presheaf.map (homOfLE le_top).op (σ k)
          = eL.inv.app _ (((Scheme.Modules.pullback j0).obj
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)).presheaf.map
              (homOfLE le_top).op
              (j0.pullbackSectionsLE
                (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ⊤ ⊤
                (by simp)
                (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (n := (1 : ℤ)) (j := 1) rfl ⊤
                  ⟨MvPolynomial.X k, MvPolynomial.X_mem_homogeneousSubmodule k⟩))) := by
            rw [hσ k, ← Scheme.Modules.Hom.naturality_apply]
        _ = eL.inv.app _ (j0.pullbackSectionsLE
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ⊤
              (L.obj.nonvanishingLocus (sU (ULift.up (av j)))) _
              (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (n := (1 : ℤ)) (j := 1) rfl ⊤
                ⟨MvPolynomial.X k, MvPolynomial.X_mem_homogeneousSubmodule k⟩)) :=
            congrArg _ (Scheme.Hom.presheaf_map_pullbackSectionsLE j0 _ ⊤ ⊤ _
              (homOfLE le_top) _)
        _ = eL.inv.app _ (j0.pullbackSectionsLE
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)
              (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (MvPolynomial.X (w j)))
              (L.obj.nonvanishingLocus (sU (ULift.up (av j)))) _
              ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1).presheaf.map
                (homOfLE le_top).op
                (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (n := (1 : ℤ)) (j := 1) rfl ⊤
                  ⟨MvPolynomial.X k, MvPolynomial.X_mem_homogeneousSubmodule k⟩))) :=
            congrArg _ (Scheme.Hom.pullbackSectionsLE_map j0 _ ⊤ _ _
              (homOfLE le_top) _ _).symm
        _ = eL.inv.app _ (j0.pullbackSectionsLE
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)
              (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (MvPolynomial.X (w j)))
              (L.obj.nonvanishingLocus (sU (ULift.up (av j)))) (le_of_eq hUeq)
              (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (n := (1 : ℤ)) (j := 1) rfl
                (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (MvPolynomial.X (w j)))
                ⟨MvPolynomial.X k, MvPolynomial.X_mem_homogeneousSubmodule k⟩)) := by
            congr 2
    have hfm : ∀ m, f m • (L.obj.presheaf.map (homOfLE le_top).op (σ (w j)) :
          Γ(L.obj, L.obj.nonvanishingLocus (sU (ULift.up (av j))))) =
        (L.obj.presheaf.map (homOfLE le_top).op (σ m) :
          Γ(L.obj, L.obj.nonvanishingLocus (sU (ULift.up (av j))))) := by
      intro m
      calc f m • (L.obj.presheaf.map (homOfLE le_top).op (σ (w j)) :
            Γ(L.obj, L.obj.nonvanishingLocus (sU (ULift.up (av j)))))
          = eL.inv.app _ (f m • (j0.pullbackSectionsLE
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)
              (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (MvPolynomial.X (w j)))
              (L.obj.nonvanishingLocus (sU (ULift.up (av j)))) (le_of_eq hUeq)
              (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (n := (1 : ℤ)) (j := 1) rfl
                (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (MvPolynomial.X (w j)))
                ⟨MvPolynomial.X (w j), MvPolynomial.X_mem_homogeneousSubmodule (w j)⟩))) := by
            rw [hmapσ (w j), Scheme.Modules.Hom.app_smul]
        _ = eL.inv.app _ (j0.pullbackSectionsLE
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)
              (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (MvPolynomial.X (w j)))
              (L.obj.nonvanishingLocus (sU (ULift.up (av j)))) (le_of_eq hUeq)
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (MvPolynomial.X (w j))).hom (TauCeti.MvPolynomial.awayXRatio (w j) m) •
                (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (n := (1 : ℤ)) (j := 1) rfl
                  (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                    (MvPolynomial.X (w j)))
                  ⟨MvPolynomial.X (w j), MvPolynomial.X_mem_homogeneousSubmodule (w j)⟩))) :=
            congrArg (eL.inv.app _) (map_smulₛₗ
              (j0.pullbackSectionsLE
                (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)
                (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (MvPolynomial.X (w j)))
                (L.obj.nonvanishingLocus (sU (ULift.up (av j)))) (le_of_eq hUeq))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (MvPolynomial.X (w j))).hom (TauCeti.MvPolynomial.awayXRatio (w j) m))
              (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (n := (1 : ℤ)) (j := 1) rfl
                (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (MvPolynomial.X (w j)))
                ⟨MvPolynomial.X (w j), MvPolynomial.X_mem_homogeneousSubmodule (w j)⟩)).symm
        _ = eL.inv.app _ (j0.pullbackSectionsLE
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)
              (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (MvPolynomial.X (w j)))
              (L.obj.nonvanishingLocus (sU (ULift.up (av j)))) (le_of_eq hUeq)
              (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (n := (1 : ℤ)) (j := 1) rfl
                (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                  (MvPolynomial.X (w j)))
                ⟨MvPolynomial.X m, MvPolynomial.X_mem_homogeneousSubmodule m⟩)) := by
            rw [hAwayCoord (w j) m]
        _ = (L.obj.presheaf.map (homOfLE le_top).op (σ m) :
              Γ(L.obj, L.obj.nonvanishingLocus (sU (ULift.up (av j))))) := by
            rw [hmapσ m]
    have hgenU : L.obj.nonvanishingLocus (sU (ULift.up (av j))) ≤
        L.obj.nonvanishingLocus
          ((L.obj.presheaf.map (homOfLE le_top).op (σ (w j))) :
            Γ(L.obj, L.obj.nonvanishingLocus (sU (ULift.up (av j))))) := by
      rw [Scheme.Modules.nonvanishingLocus_map, hUeqσ]
      exact le_inf le_rfl le_rfl
    have hτmem : ∀ m, f m ∈ Set.range
        (MvPolynomial.eval₂Hom ((T.presheaf.map (homOfLE le_top).op).hom.comp c)
          (fun bU : ULift (Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1)) =>
            T.presheaf.map (homOfLE le_rfl).op
              (L.sectionRatio sU (ULift.up (av j)) bU))) := by
      intro m
      have hτeq : f m =
          ∑ b : Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1),
            ((((T.presheaf.map (homOfLE le_top).op).hom.comp c) (s'.repr (σ m) b)) :
              Γ(T, L.obj.nonvanishingLocus (sU (ULift.up (av j))))) •
              (T.presheaf.map (homOfLE le_rfl).op
                (L.sectionRatio sU (ULift.up (av j)) (ULift.up b))) := by
        apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus hgenU
        dsimp only
        calc f m • (L.obj.presheaf.map (homOfLE le_top).op (σ (w j)) :
              Γ(L.obj, L.obj.nonvanishingLocus (sU (ULift.up (av j)))))
            = (L.obj.presheaf.map (homOfLE le_top).op (σ m) :
                Γ(L.obj, L.obj.nonvanishingLocus (sU (ULift.up (av j))))) := hfm m
          _ = L.obj.presheaf.map (homOfLE le_top).op
                (∑ b, (s'.repr (σ m) b) • s' b) := congrArg _ (hexp_basis m)
          _ = ∑ b, ((((T.presheaf.map (homOfLE le_top).op).hom.comp c) (s'.repr (σ m) b)) :
                Γ(T, L.obj.nonvanishingLocus (sU (ULift.up (av j))))) •
                (L.obj.presheaf.map (homOfLE le_top).op (s' b)) := by
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro b _
              show L.obj.presheaf.map (homOfLE le_top).op
                ((Scheme.Modules.baseRingToGlobalSections K T (s'.repr (σ m) b)) • s' b) = _
              rw [Scheme.Modules.map_smul]
              congr 1
              simp [Scheme.Modules.baseRingToGlobalSections_apply, c]
          _ = (∑ b, ((((T.presheaf.map (homOfLE le_top).op).hom.comp c) (s'.repr (σ m) b)) :
                Γ(T, L.obj.nonvanishingLocus (sU (ULift.up (av j))))) •
                (T.presheaf.map (homOfLE le_rfl).op
                  (L.sectionRatio sU (ULift.up (av j)) (ULift.up b)))) •
                (L.obj.presheaf.map
                  (L.obj.nonvanishingLocus (sU (ULift.up (av j)))).leTop.op (σ (w j))) := by
              rw [Finset.sum_smul]
              apply Finset.sum_congr rfl
              intro b _
              rw [show σ (w j) = sU (ULift.up (av j)) from (hs'_av j).symm, smul_eq_mul, mul_smul,
                InvertibleSheaf.map_sectionRatio_smul L sU (ULift.up (av j)) (ULift.up b) le_rfl,
                show s' b = sU (ULift.up b) from rfl]
              congr 2
      refine ⟨∑ b, MvPolynomial.C (s'.repr (σ m) b) * MvPolynomial.X (ULift.up b), ?_⟩
      rw [hτeq]
      simp [map_sum, smul_eq_mul]
    have hf : Function.Surjective
        (MvPolynomial.eval₂Hom ((T.presheaf.map (homOfLE le_top).op).hom.comp c)
          (fun bU : ULift (Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1)) =>
            T.presheaf.map (homOfLE le_rfl).op
              (L.sectionRatio sU (ULift.up (av j)) bU))) := by
      intro g0
      obtain ⟨p', hp'⟩ := hΦsurjτ g0
      have hmem : ∀ p'' : MvPolynomial (Fin (N + 1)) K,
          MvPolynomial.eval₂Hom ((T.presheaf.map (homOfLE le_top).op).hom.comp c) f p'' ∈
            Set.range (MvPolynomial.eval₂Hom
              ((T.presheaf.map (homOfLE le_top).op).hom.comp c)
              (fun bU : ULift (Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1)) =>
                T.presheaf.map (homOfLE le_rfl).op
                  (L.sectionRatio sU (ULift.up (av j)) bU))) := by
        intro p''
        induction p'' using MvPolynomial.induction_on with
        | C a => exact ⟨MvPolynomial.C a, by simp⟩
        | add p₁ p₂ ih₁ ih₂ =>
          obtain ⟨q₁, hq₁⟩ := ih₁
          obtain ⟨q₂, hq₂⟩ := ih₂
          exact ⟨q₁ + q₂, by rw [map_add, map_add, hq₁, hq₂]⟩
        | mul_X p₁ m ih =>
          obtain ⟨q₁, hq₁⟩ := ih
          obtain ⟨q₂, hq₂⟩ := hτmem m
          exact ⟨q₁ * q₂, by
            rw [map_mul, map_mul, hq₁, hq₂, MvPolynomial.eval₂Hom_X']⟩
      obtain ⟨q, hq⟩ := hmem p'
      exact ⟨q, hq.trans hp'⟩
    exact InvertibleSheaf.surjective_coordinateRingHom_of_generators L sU c
      (ULift.up (av j)) rfl
      (fun bU => T.presheaf.map (homOfLE le_rfl).op
        (L.sectionRatio sU (ULift.up (av j)) bU)) hf id (fun b => rfl)
  have hproper : IsProper (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)) := by
    have hcc : T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = T ↘ Spec (.of K) :=
      Stacks.Blowup.toSpecΓ_comp_specMap_specHomRingHom (T ↘ Spec (.of K))
    rw [hcc]
    infer_instance
  obtain ⟨j', hclosed, hstruct, hpre, hchartform⟩ :=
    projectiveMap_transport_chart_formula L c rfl hproper s' hcover_s'
      (fun j : Fin rw_ => ULift.up (av j)) hcover_sub
      (fun j => by
        show IsAffineOpen (L.obj.nonvanishingLocus (s' (av j)))
        rw [hs'_av j, hnvσ (w j)]
        exact IsAffineHom.isAffine_preimage _ (Proj.isAffineOpen_basicOpen_X K (w j)))
      hcoord_surj
  rw [IsVeryAmple_iff]
  refine ⟨Module.finrank K Γ(L.obj, ⊤) - 1, s', j', hclosed, ?_, ?_⟩
  · show j' ≫ Proj.toSpecZero _ ≫ Spec.map _ = T ↘ Spec (.of K)
    rw [← Proj.toSpecCoeff_def]
    exact hstruct
  · intro i
    have hU' : j' ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule
          (Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1)) K) (MvPolynomial.X i) =
        L.obj.nonvanishingLocus (s' i) := hpre i
    obtain ⟨t, ht⟩ := HodgeAtoms.exists_trivialization_generator_eq L.obj
      (L.obj.presheaf.map
        (j' ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule
          (Fin ((Module.finrank K Γ(L.obj, ⊤) - 1) + 1)) K) (MvPolynomial.X i)).leTop.op
          (s' i))
      (by rw [Scheme.Modules.nonvanishingLocus_map, ← hU']; exact le_inf le_rfl le_rfl)
    refine ⟨t, ht.symm, fun a => ?_⟩
    exact hchartform i a


end HodgeAtoms
