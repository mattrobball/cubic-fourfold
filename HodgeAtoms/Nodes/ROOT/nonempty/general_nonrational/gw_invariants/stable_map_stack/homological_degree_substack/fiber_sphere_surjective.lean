module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberComponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.normalization_h2_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.generic_points.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Morphisms.Projective
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Normalization.Basic
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- A point with a chart to a real normed space has arbitrarily small neighbourhoods that
deformation retract onto it. -/
private lemma exists_contractible_nhds_of_chart {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : OpenPartialHomeomorph X E) {y : X}
    (hy : y ∈ e.source) (U : Set X) (hU : IsOpen U) (hyU : y ∈ U) :
    ∃ V : Set X, IsOpen V ∧ ∃ hyV : y ∈ V, V ⊆ U ∧
      Nonempty ((ContinuousMap.id ↥V).HomotopyRel
        (ContinuousMap.const ↥V ⟨y, hyV⟩) {⟨y, hyV⟩}) := by
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have hyW : e y ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hy, by simpa [e.left_inv hy] using hyU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW _ hyW
  set V : Set X := e.source ∩ e ⁻¹' Metric.ball (e y) r with hV
  have hVopen : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  have hyV : y ∈ V := ⟨hy, Metric.mem_ball_self hr⟩
  have hVU : V ⊆ U := by
    intro v hv
    have h := (hball hv.2).2
    simpa [e.left_inv hv.1] using h
  have hseg : ∀ (t : unitInterval) (v : ↥V),
      (1 - (t : ℝ)) • e v.1 + (t : ℝ) • e y ∈ Metric.ball (e y) r := by
    intro t v
    exact convex_ball (e y) r v.2.2 (Metric.mem_ball_self hr)
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
  have hmem : ∀ (t : unitInterval) (v : ↥V),
      e.symm ((1 - (t : ℝ)) • e v.1 + (t : ℝ) • e y) ∈ V := by
    intro t v
    have htarget := (hball (hseg t v)).1
    refine ⟨e.map_target htarget, ?_⟩
    change e (e.symm _) ∈ Metric.ball (e y) r
    rw [e.right_inv htarget]
    exact hseg t v
  have hev : Continuous (fun v : ↥V => e v.1) :=
    e.continuousOn.comp_continuous continuous_subtypeVal (fun v => v.2.1)
  have hcont : Continuous (fun q : unitInterval × ↥V =>
      e.symm ((1 - (q.1 : ℝ)) • e q.2.1 + (q.1 : ℝ) • e y)) := by
    refine e.continuousOn_symm.comp_continuous ?_ (fun q => (hball (hseg q.1 q.2)).1)
    have h1 : Continuous (fun q : unitInterval × ↥V => (q.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub h1).smul (hev.comp continuous_snd)).add (h1.smul continuous_const)
  refine ⟨V, hVopen, hyV, hVU, ⟨{
    toFun := fun q => ⟨e.symm ((1 - (q.1 : ℝ)) • e q.2.1 + (q.1 : ℝ) • e y), hmem q.1 q.2⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := fun v => ?_
    map_one_left := fun v => ?_
    prop' := fun t v hv => ?_ }⟩⟩
  · apply Subtype.ext
    simp [e.left_inv v.2.1]
  · apply Subtype.ext
    simp [e.left_inv hy]
  · have hvy : v.1 = y := congrArg Subtype.val (Set.mem_singleton_iff.1 hv)
    apply Subtype.ext
    change e.symm ((1 - (t : ℝ)) • e v.1 + (t : ℝ) • e y) = v.1
    rw [hvy, ← add_smul, sub_add_cancel, one_smul, e.left_inv hy]

/-- The complex points of a proper nodal curve are covered on `H₂` by the projective lines
of an explicit parametrization of the components of its normalization. -/
private theorem sphereMaps_homologyTwo_surjective {D : Scheme.{0}} (ρ : D ⟶ B)
    [AlgebraicGeometry.IsProjective ρ] [PrestableFamily ρ] [IsReduced D] [IsNoetherian D]
    [QuasiCompact D.fromGenericPointScheme] [QuasiSeparated D.fromGenericPointScheme]
    [IsNoetherian D.fromGenericPointScheme.normalization]
    (hDim : ∀ Z ∈ irreducibleComponents D, topologicalKrullDim Z = 1)
    {I : Type} [Finite I]
    (Z : I → Set D.fromGenericPointScheme.normalization)
    (hZ : ∀ i, Z i ∈ irreducibleComponents D.fromGenericPointScheme.normalization)
    (hZsurj : ∀ W ∈ irreducibleComponents D.fromGenericPointScheme.normalization, ∃ i, Z i = W)
    (hZinj : Function.Injective Z)
    (iso : ∀ i, ℙ(Fin 2; B) ≅
      (D.fromGenericPointScheme.normalization.irreducibleComponentOpen (Z i)).toScheme)
    (ν : I → (P ⟶ Over.mk ρ))
    (hν : ∀ i, (ν i).left = (iso i).hom ≫
      (D.fromGenericPointScheme.normalization.irreducibleComponentOpen (Z i)).ι ≫
      D.fromGenericPointScheme.fromNormalization) :
    Function.Surjective (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom
      (⟨fun x : Σ _ : I, ComplexPoint P => Point.map (ν x.1) x.2,
        continuous_sigma fun i => (Point.continuousMap (ν i)).continuous⟩ :
        C(Σ _ : I, ComplexPoint P, ComplexPoint (Over.mk ρ))))) := by
  classical
  have : SmoothOfRelativeDimension 1 (P).hom := projective_space_smooth_relative_dimension 1
  have : AlgebraicGeometry.IsProjective (P).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  have : AlgebraicGeometry.IsProjective (Over.mk ρ).hom := inferInstanceAs (AlgebraicGeometry.IsProjective ρ)
  have : IsProper (Over.mk ρ).hom := inferInstanceAs (IsProper ρ)
  have : LocallyOfFiniteType (Over.mk ρ).hom := inferInstanceAs (LocallyOfFiniteType ρ)
  have : LocallyOfFiniteType (P).left.toSpecΓ ∨ True := Or.inr trivial
  set fn := D.fromGenericPointScheme.fromNormalization with hfn
  obtain ⟨_, _, _, hfin, _, hcomp⟩ := generic_point_normalization_geometry ℂ D ρ hDim
  have : IsFinite fn := hfin
  have hopen : ∀ i, (D.fromGenericPointScheme.normalization.irreducibleComponentOpen (Z i) :
      Set D.fromGenericPointScheme.normalization) = Z i := fun i => (hcomp (Z i) (hZ i)).1
  have hfnsurj : Function.Surjective fn := by
    have : IsDominant fn := inferInstance
    have : Surjective fn :=
      surjective_of_isDominant_of_isClosed_range fn fn.isClosedMap.isClosed_range
    exact fn.surjective
  set G : I → ((P).left ⟶ D) := fun i => (iso i).hom ≫
    (D.fromGenericPointScheme.normalization.irreducibleComponentOpen (Z i)).ι ≫ fn with hG
  have hGν : ∀ (i : I) (z : ComplexPoint P),
      (Point.map (ν i) z).underlying = G i z.underlying := by
    intro i z
    rw [Point.underlying_map, hν i]
  have hGfin : ∀ (i : I) (S : Set D), S.Finite → {t | G i t ∈ S}.Finite := by
    intro i S hS
    have h1 : (fn ⁻¹' S).Finite := fn.finite_preimage hS
    have h2 : Function.Injective ((iso i).hom ≫
        (D.fromGenericPointScheme.normalization.irreducibleComponentOpen (Z i)).ι) :=
      ((iso i).hom ≫
        (D.fromGenericPointScheme.normalization.irreducibleComponentOpen (Z i)).ι).isOpenEmbedding.injective
    exact (h1.preimage h2.injOn).subset (fun t ht => ht)
  have huinj : Function.Injective (Point.underlying : ComplexPoint (Over.mk ρ) → D) :=
    ComplexPoint.underlying_injective_of_locallyOfFiniteType (X := Over.mk ρ)
  have hPinj : Function.Injective (Point.underlying : ComplexPoint P → (P).left) :=
    ComplexPoint.underlying_injective_of_locallyOfFiniteType (X := P)
  have hclosed : ∀ x : ComplexPoint (Over.mk ρ), IsClosed ({x.underlying} : Set D) := by
    intro x
    have : IsClosedImmersion x.left := TauCeti.isClosedImmersion_section x
    have hrange : Set.range x.left = {x.underlying} := by
      have : Subsingleton (Over.mk (𝟙 B)).left :=
        inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
      apply Set.Subset.antisymm
      · rintro _ ⟨b, rfl⟩
        rw [Subsingleton.elim b (IsLocalRing.closedPoint ℂ)]
        rfl
      · rintro _ rfl
        exact ⟨IsLocalRing.closedPoint ℂ, rfl⟩
    rw [← hrange]
    exact x.left.isClosedEmbedding.isClosed_range
  set p : C(Σ _ : I, ComplexPoint P, ComplexPoint (Over.mk ρ)) :=
    ⟨fun x : Σ _ : I, ComplexPoint P => Point.map (ν x.1) x.2,
      continuous_sigma fun i => (Point.continuousMap (ν i)).continuous⟩ with hp
  have hsurj : Function.Surjective p := by
    intro x
    obtain ⟨n, hn⟩ := hfnsurj x.underlying
    obtain ⟨i, hi⟩ := hZsurj _ (irreducibleComponent_mem_irreducibleComponents n)
    have hnZ : n ∈ (D.fromGenericPointScheme.normalization.irreducibleComponentOpen (Z i) :
        Set D.fromGenericPointScheme.normalization) := by
      rw [hopen i, hi]
      exact mem_irreducibleComponent
    set t : (P).left := (iso i).inv ⟨n, hnZ⟩ with ht
    have hGt : G i t = x.underlying := by
      have h : (iso i).hom t = ⟨n, hnZ⟩ := by
        change ((iso i).inv ≫ (iso i).hom) ⟨n, hnZ⟩ = _
        rw [Iso.inv_hom_id]
        rfl
      change fn ((D.fromGenericPointScheme.normalization.irreducibleComponentOpen (Z i)).ι
        ((iso i).hom t)) = _
      rw [h]
      exact hn
    have : JacobsonSpace (P).left :=
      LocallyOfFiniteType.jacobsonSpace (P).hom
    have hC : IsClosed (G i ⁻¹' {x.underlying}) := (hclosed x).preimage (G i).continuous
    obtain ⟨t', ht', hcl⟩ := nonempty_inter_closedPoints (Z := G i ⁻¹' {x.underlying})
      ⟨t, hGt⟩ hC.isLocallyClosed
    let z : ComplexPoint P := Over.homMk (pointOfClosedPoint (P).hom t' hcl)
      (pointOfClosedPoint_comp (P).hom t' hcl)
    have hz : z.underlying = t' := pointOfClosedPoint_apply (P).hom t' hcl _
    refine ⟨⟨i, z⟩, huinj ?_⟩
    change (Point.map (ν i) z).underlying = x.underlying
    rw [hGν, hz]
    exact ht'
  letI : D.Over B := ⟨ρ⟩
  have : IsProper (D ↘ B) := inferInstanceAs (IsProper ρ)
  have hsm : ((ρ.smoothLocus : Set D)ᶜ).Finite :=
    Scheme.finite_compl_smoothLocus (K := ℂ) D
      (inferInstance : PrestableFamily ρ).atWorstNodalOfRelativeDimensionOne
  set F : Set (ComplexPoint (Over.mk ρ)) := {y | y.underlying ∉ ρ.smoothLocus} with hF
  have hFfin : F.Finite := hsm.preimage huinj.injOn
  have hF'fin : (p ⁻¹' F).Finite := by
    have h : ∀ i, {z : ComplexPoint P | G i z.underlying ∈ (ρ.smoothLocus : Set D)ᶜ}.Finite :=
      fun i => ((hGfin i _ hsm).preimage (f := Point.underlying) hPinj.injOn).subset
        (fun z hz => hz)
    apply Set.Finite.subset (Set.finite_iUnion fun i => (h i).image (Sigma.mk i))
    rintro ⟨i, z⟩ hz
    have hz' : G i z.underlying ∈ (ρ.smoothLocus : Set D)ᶜ := by
      change G i z.underlying ∉ ρ.smoothLocus
      rw [← hGν]
      exact hz
    exact Set.mem_iUnion.2 ⟨i, Set.mem_image_of_mem _ hz'⟩
  have : QuasiCompact (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_compact ℂ D ρ
  have : QuasiSeparated (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_separated ℂ D ρ
  have hfninj : ∀ n₁ n₂ : D.fromGenericPointScheme.normalization, fn n₁ = fn n₂ →
      fn n₁ ∈ ρ.smoothLocus → n₁ = n₂ := by
    intro n₁ n₂ h12 h1
    obtain ⟨φ, hφ⟩ := exists_fromGenericPointScheme_normalization_iso D
    set gS := Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint) with hgS
    have hiso := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus
      (k := ℂ) ρ
    change IsIso (morphismRestrict gS.fromNormalization ρ.smoothLocus) at hiso
    have hfac : ∀ n, gS.fromNormalization (φ.hom n) = fn n := by
      intro n
      change (φ.hom ≫ gS.fromNormalization) n = fn n
      rw [hφ]
    have hm1 : φ.hom n₁ ∈ gS.fromNormalization ⁻¹ᵁ ρ.smoothLocus := by
      change gS.fromNormalization (φ.hom n₁) ∈ ρ.smoothLocus
      rw [hfac]
      exact h1
    have hm2 : φ.hom n₂ ∈ gS.fromNormalization ⁻¹ᵁ ρ.smoothLocus := by
      change gS.fromNormalization (φ.hom n₂) ∈ ρ.smoothLocus
      rw [hfac, ← h12]
      exact h1
    have hsub : (⟨φ.hom n₁, hm1⟩ : gS.fromNormalization ⁻¹ᵁ ρ.smoothLocus) =
        ⟨φ.hom n₂, hm2⟩ := by
      apply (morphismRestrict gS.fromNormalization ρ.smoothLocus).isOpenEmbedding.injective
      apply Subtype.ext
      refine (morphismRestrict_base_coe _ _ _).trans (Eq.trans ?_ (morphismRestrict_base_coe _ _ _).symm)
      exact (hfac n₁).trans (h12.trans (hfac n₂).symm)
    exact φ.hom.isOpenEmbedding.injective (congrArg Subtype.val hsub)
  have hinj : Set.InjOn p (p ⁻¹' F)ᶜ := by
    rintro ⟨i, z⟩ ha ⟨j, w⟩ _ h
    have hsmooth : G i z.underlying ∈ ρ.smoothLocus := by
      rw [← hGν]
      exact not_not.1 ha
    have hG' : G i z.underlying = G j w.underlying := by
      rw [← hGν, ← hGν]
      exact congrArg Point.underlying h
    set m₁ := (iso i).hom z.underlying with hm₁
    set m₂ := (iso j).hom w.underlying with hm₂
    have hn : m₁.1 = m₂.1 := hfninj _ _ hG' hsmooth
    have h1 : m₁.1 ∈ Z i := (Set.ext_iff.1 (hopen i) _).1 m₁.2
    have h2 : m₁.1 ∈ Z j := hn ▸ (Set.ext_iff.1 (hopen j) _).1 m₂.2
    have hji : Z j ⊆ Z i := by
      have hZopen : IsOpen (Z i) := by
        rw [← hopen i]
        exact (D.fromGenericPointScheme.normalization.irreducibleComponentOpen (Z i)).isOpen
      have h := subset_closure_inter_of_isPreirreducible_of_isOpen
        (hZ j).1.isPreirreducible hZopen ⟨m₁.1, h2, h1⟩
      exact h.trans (closure_minimal Set.inter_subset_right
        (isClosed_of_mem_irreducibleComponents _ (hZ i)))
    have hij : i = j :=
      hZinj (Set.Subset.antisymm ((hZ j).2 (hZ i).1 hji) hji)
    subst hij
    have hm : m₁ = m₂ := Subtype.ext hn
    have hz : z.underlying = w.underlying := (iso i).hom.isOpenEmbedding.injective hm
    rw [hPinj hz]
  have hD : ∀ y ∈ p ⁻¹' F, ∀ U : Set (Σ _ : I, ComplexPoint P), IsOpen U → y ∈ U →
      ∃ V : Set (Σ _ : I, ComplexPoint P), IsOpen V ∧ ∃ hy : y ∈ V, V ⊆ U ∧
        Nonempty ((ContinuousMap.id ↥V).HomotopyRel
          (ContinuousMap.const ↥V ⟨y, hy⟩) {⟨y, hy⟩}) := by
    rintro ⟨i, z⟩ _ U hU hyU
    have : Nonempty (ComplexPoint P) := ⟨z⟩
    set e₀ := (Topology.IsOpenEmbedding.toOpenPartialHomeomorph
      (Sigma.mk (β := fun _ : I => ComplexPoint P) i) .sigmaMk).symm with he₀
    set e := e₀.trans (chartAt (Fin 1 → ℂ) z) with he
    have hy : (⟨i, z⟩ : Σ _ : I, ComplexPoint P) ∈ e.source := by
      have h0 : e₀ ⟨i, z⟩ = z :=
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ .sigmaMk
      refine ⟨?_, ?_⟩
      · change (⟨i, z⟩ : Σ _ : I, ComplexPoint P) ∈ e₀.source
        rw [he₀]
        exact ⟨z, trivial, rfl⟩
      · change e₀ ⟨i, z⟩ ∈ (chartAt (Fin 1 → ℂ) z).source
        rw [h0]
        exact mem_chart_source _ z
    exact exists_contractible_nhds_of_chart e hy U hU hyU
  exact normalizationHomologyTwo_surjective p.continuous hsurj hFfin hF'fin hinj hD

/-- For a parametrized fiber of a genus-zero marked map with projective marked curve, the
component spheres map to the fiber inside the complex points of the total curve, and their
disjoint union covers the second homology of that fiber. -/
theorem exists_fiber_sphereMaps_homologyTwo_surjective (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S)
    (p : ComplexFiberParametrization Y n ξ s) [AlgebraicGeometry.IsProjective ξ.of.obj.curve.toBase]
    [IsSeparated S.hom] [LocallyOfFiniteType S.hom]
    (ν : complexFiberComponents Y n ξ s → (P ⟶ Over.mk (ξ.of.obj.curve.toBase ≫ S.hom)))
    (hν : ∀ v, (ν v).left = (p.iso v).hom ≫
      ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
        (p.component v)).ι ≫
      (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ≫
      pullback.fst ξ.of.obj.curve.toBase s.left) :
    ∃ (ν₀ : complexFiberComponents Y n ξ s → C(ComplexPoint P,
          ↥(Point.map (Over.homMk ξ.of.obj.curve.toBase rfl :
            Over.mk (ξ.of.obj.curve.toBase ≫ S.hom) ⟶ S) ⁻¹' {s})))
      (F : C(Σ _ : complexFiberComponents Y n ξ s, ComplexPoint P,
          ↥(Point.map (Over.homMk ξ.of.obj.curve.toBase rfl :
            Over.mk (ξ.of.obj.curve.toBase ≫ S.hom) ⟶ S) ⁻¹' {s}))),
      (∀ w x, F ⟨w, x⟩ = ν₀ w x) ∧ (∀ w x, (ν₀ w x).1 = Point.map (ν w) x) ∧
        Function.Surjective (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom F)) := by
  classical
  let π := ξ.of.obj.curve.toBase
  set q : Over.mk (π ≫ S.hom) ⟶ S := Over.homMk π rfl with hq
  set ρ := pullback.snd π s.left with hρ
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  have : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s.left))
  have : AlgebraicGeometry.IsProjective ρ :=
    (isProjective_pullback_fst π s.left).1 (inferInstanceAs (AlgebraicGeometry.IsProjective ξ.of.obj.curve.toBase))
  have hn := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal π ℂ s.left
  have : IsReduced (pullback π s.left) := hn.1
  have hsec : s.left ≫ S.hom = 𝟙 B := s.w
  have hjw : pullback.fst π s.left ≫ (π ≫ S.hom) = ρ := by
    rw [← Category.assoc, pullback.condition, Category.assoc, hsec]
    exact Category.comp_id _
  set j : Over.mk ρ ⟶ Over.mk (π ≫ S.hom) := Over.homMk (pullback.fst π s.left) hjw with hj
  have hbij : Function.Bijective (fun t : complexFiberComponents Y n ξ s => (⟨p.component t,
      p.component_mem t⟩ : irreducibleComponents
        (pullback π s.left).fromGenericPointScheme.normalization)) := by
    obtain ⟨_, _, _, _, hb, _⟩ :=
      generic_point_normalization_geometry ℂ (pullback π s.left) ρ hn.2.1
    exact p.bijective_component hb
  have hρν : ∀ v, ((p.iso v).hom ≫
      ((pullback π s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
        (p.component v)).ι ≫ (pullback π s.left).fromGenericPointScheme.fromNormalization) ≫ ρ =
      (P).hom := by
    intro v
    simp only [Category.assoc]
    exact p.iso_over v
  set μ : complexFiberComponents Y n ξ s → (P ⟶ Over.mk ρ) := fun v =>
    Over.homMk ((p.iso v).hom ≫
      ((pullback π s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
        (p.component v)).ι ≫ (pullback π s.left).fromGenericPointScheme.fromNormalization)
      (hρν v) with hμ
  have hμν : ∀ v, μ v ≫ j = ν v := by
    intro v
    apply Over.OverMorphism.ext
    rw [hν v]
    simp only [hμ, hj, Over.comp_left, Over.homMk_left, Category.assoc]
    rfl
  have hsurjμ := sphereMaps_homologyTwo_surjective ρ hn.2.1 p.component p.component_mem
    (fun W hW => by
      obtain ⟨v, hv⟩ := hbij.2 ⟨W, hW⟩
      exact ⟨v, congrArg Subtype.val hv⟩)
    (fun v w h => hbij.1 (Subtype.ext h)) p.iso μ (fun v => rfl)
  have hjq : ∀ y : ComplexPoint (Over.mk ρ), Point.map q (Point.map j y) = s := by
    intro y
    apply Over.OverMorphism.ext
    have hy : y.left ≫ ρ = 𝟙 B := y.w
    change (y.left ≫ pullback.fst π s.left) ≫ π = s.left
    rw [Category.assoc, pullback.condition, ← Category.assoc, hy]
    exact Category.id_comp _
  set N : Set (ComplexPoint (Over.mk (π ≫ S.hom))) := Point.map q ⁻¹' {s} with hN
  set k : C(ComplexPoint (Over.mk ρ), ↥N) :=
    ⟨fun y => ⟨Point.map j y, hjq y⟩,
      (Point.continuousMap j).continuous.subtype_mk _⟩ with hk
  have hkinj : Function.Injective k := by
    intro y y' h
    have h' : y.left ≫ pullback.fst π s.left = y'.left ≫ pullback.fst π s.left :=
      congrArg (fun z : ↥N => z.1.left) h
    apply Over.OverMorphism.ext
    apply pullback.hom_ext h'
    have hy : y.left ≫ ρ = 𝟙 B := y.w
    have hy' : y'.left ≫ ρ = 𝟙 B := y'.w
    exact hy.trans hy'.symm
  have hksurj : Function.Surjective k := by
    rintro ⟨x, hx⟩
    have hx' : x.left ≫ π = s.left := congrArg CommaMorphism.left (Set.mem_singleton_iff.1 hx)
    set l := pullback.lift x.left (𝟙 B) (hx'.trans (Category.id_comp _).symm) with hl
    have hlρ : l ≫ ρ = 𝟙 B := pullback.lift_snd _ _ _
    refine ⟨Over.homMk l hlρ, Subtype.ext (Over.OverMorphism.ext ?_)⟩
    exact pullback.lift_fst _ _ _
  have : AlgebraicGeometry.IsProjective (Over.mk ρ).hom := inferInstanceAs (AlgebraicGeometry.IsProjective ρ)
  have : LocallyOfFiniteType (Over.mk ρ).hom := inferInstanceAs (LocallyOfFiniteType ρ)
  have : LocallyOfFiniteType (Over.mk (π ≫ S.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (π ≫ S.hom))
  have : IsClosedImmersion s.left := TauCeti.isClosedImmersion_section s
  have : IsClosedImmersion j.left :=
    inferInstanceAs (IsClosedImmersion (pullback.fst π s.left))
  have hemb : Topology.IsEmbedding (Point.map j) :=
    ComplexPoint.isEmbedding_map_of_closedImmersion j
  have hkemb : Topology.IsEmbedding k := hemb.codRestrict N hjq
  set h : ComplexPoint (Over.mk ρ) ≃ₜ ↥N :=
    hkemb.toHomeomorphOfSurjective hksurj with hh
  refine ⟨fun v => (k.comp (Point.continuousMap (μ v))),
    k.comp ⟨fun x : Σ _ : complexFiberComponents Y n ξ s, ComplexPoint P => Point.map (μ x.1) x.2,
      continuous_sigma fun i => (Point.continuousMap (μ i)).continuous⟩,
    fun w x => rfl, fun w x => ?_, ?_⟩
  · change Point.map j (Point.map (μ w) x) = Point.map (ν w) x
    rw [← hμν w, Point.map_comp_apply]
  · rw [TopCat.ofHom_comp]
    intro z
    have hz : Function.Surjective (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom k)) := by
      have hiso : (TopCat.ofHom k) = (TopCat.isoOfHomeo h).hom := rfl
      intro u
      refine ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.isoOfHomeo h).inv u, ?_⟩
      rw [hiso]
      simp only [IntegralKronecker.integralHomologyMap_def]
      rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      rfl
    obtain ⟨u, hu⟩ := hz z
    obtain ⟨t, ht⟩ := hsurjμ u
    refine ⟨t, ?_⟩
    rw [← hu, ← ht]
    simp only [IntegralKronecker.integralHomologyMap_def, Functor.map_comp,
      AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
end HodgeAtoms
