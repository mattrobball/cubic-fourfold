module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.chart_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.divisor_of_function
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.function_field_lift
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.CanonicalSection
import TauCeti.AlgebraicGeometry.CartierDivisor.ClassGroup
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.Glue.PushForward

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

namespace HodgeAtoms

universe u

/-- A line bundle with two global sections whose nonvanishing loci are affine and cover the
scheme is ample. -/
theorem isAmple_of_two_sections {X : Scheme.{u}} (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    [CompactSpace X] (s t : Γ(L.obj, ⊤))
    (hs : IsAffineOpen (L.obj.nonvanishingLocus s))
    (ht : IsAffineOpen (L.obj.nonvanishingLocus t))
    (hcov : L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus t = ⊤) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk L).IsAmple where
  compactSpace := ‹CompactSpace X›
  exists_isAffineOpen_nonvanishingLocus x := by
    have hx : x ∈ (L.obj.nonvanishingLocus s : Set X) ∪ (L.obj.nonvanishingLocus t : Set X) := by
      have h : x ∈ (L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus t : X.Opens) := by
        rw [hcov]
        exact TopologicalSpace.Opens.mem_top x
      exact h
    rw [Set.mem_union] at hx
    rcases hx with hx | hx
    · exact ⟨1, Nat.one_pos, L, (pow_one _).symm, s, hx, hs⟩
    · exact ⟨1, Nat.one_pos, L, (pow_one _).symm, t, hx, ht⟩

/-- A section `s` of `r : P ⟶ Y` that is the zero section of an affine-line chart of `P` over `Y` is
an effective Cartier divisor. -/
theorem isEffectiveCartier_ker_of_affineLine_chart {P Y : Scheme.{u}} (r : P ⟶ Y) [IsSeparated r]
    (j : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j] (hj : j ≫ r = AffineSpace PUnit Y ↘ Y)
    (s : Y ⟶ P) [IsClosedImmersion s] (hs : s = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j) :
    s.ker.IsEffectiveCartier := by
  have hsr : s ≫ r = 𝟙 Y := by
    rw [hs, Category.assoc, hj]
    exact AffineSpace.homOfVector_over _ _
  have hU : Set.range s ⊆ (j.opensRange : Set P) := by
    rintro x ⟨y, rfl⟩
    rw [hs]
    exact Scheme.Hom.mem_opensRange.mpr ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  have hsm : SmoothOfRelativeDimension 1 (j.opensRange.ι ≫ r) := by
    let e := IsOpenImmersion.isoOfRangeEq j j.opensRange.ι (by simp)
    have h1 : e.inv ≫ j = j.opensRange.ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    have hfac : j.opensRange.ι ≫ r = e.inv ≫ (AffineSpace PUnit Y ↘ Y) := by
      rw [← h1, Category.assoc, hj]
    rw [hfac]
    have hv : SmoothOfRelativeDimension 1 (AffineSpace PUnit Y ↘ Y) :=
      AffineSpace.smoothOfRelativeDimension_of_card_eq (n := PUnit) (S := Y) (m := 1) (by simp)
    have hloc : IsZariskiLocalAtSource
        (fun {X Y : Scheme} (f : X ⟶ Y) => SmoothOfRelativeDimension 1 f) := inferInstance
    exact IsZariskiLocalAtSource.comp
      (P := fun {X Y : Scheme} (f : X ⟶ Y) => SmoothOfRelativeDimension 1 f) hv e.inv
  exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id (f := r) s hsr j.opensRange hU

/-- The line bundle of an effective Cartier divisor on an integral scheme has a global section whose
nonvanishing locus is the complement of the divisor. -/
theorem exists_nonvanishingLocus_eq_support_compl {P : Scheme.{u}} [IsIntegral P]
    {I : P.IdealSheafData} (hI : I.IsEffectiveCartier) (M : InvertibleSheaf P)
    (hM : LineBundleClass.mk M = (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) :
    ∃ s : Γ(M.obj, ⊤), M.obj.nonvanishingLocus s = I.support.compl := by
  obtain ⟨t, ht⟩ : (⊤ : P.Opens) ∈
      Set.range ((InvertibleSheaf.trivial P).obj.nonvanishingLocus (U := ⊤)) := by
    rw [InvertibleSheaf.range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one
      LineBundleClass.mk_trivial]
    exact ⟨1, P.basicOpen_of_isUnit isUnit_one⟩
  obtain ⟨s, hs⟩ := hI.exists_nonvanishingLocus_eq_inf_support_compl (n := 1) one_pos (M := M)
    (by rw [LineBundleClass.mk_trivial, one_mul, pow_one, hM]) t
  exact ⟨s, by rw [hs, ht, top_inf_eq]⟩

/-- In the two-chart model of the projective line over `Y`, with integral total space, the two zero
sections have the same line bundle class. -/
theorem mk_ker_eq_mk_ker_of_two_charts {P Y : Scheme.{u}} [IsIntegral P]
    (j0 j1 : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (s0 s1 : Y ⟶ P) [IsClosedImmersion s0] [IsClosedImmersion s1]
    (hs0 : s0 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j0)
    (hs1 : s1 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j1)
    (hr0 : Set.range j0 = (Set.range s1)ᶜ) (hr1 : Set.range j1 = (Set.range s0)ᶜ)
    (hoverlap : ∀ (Z : Scheme.{u}) (a b : Z ⟶ AffineSpace PUnit Y), a ≫ j0 = b ≫ j1 →
      a.appTop (AffineSpace.coord Y PUnit.unit) * b.appTop (AffineSpace.coord Y PUnit.unit) = 1)
    (h0 : s0.ker.IsEffectiveCartier) (h1 : s1.ker.IsEffectiveCartier) :
    LineBundleClass.mk h0.toInvertibleSheaf = LineBundleClass.mk h1.toInvertibleSheaf := by
  let t : Γ(AffineSpace PUnit Y, ⊤) := AffineSpace.coord Y PUnit.unit
  have hcov : ∀ x : P, (∃ a, j0 a = x) ∨ ∃ a, j1 a = x := by
    intro x
    by_cases hx : x ∈ Set.range j0
    · exact Or.inl hx
    · rw [hr0, Set.mem_compl_iff, not_not] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [hs1]
      exact Or.inr ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  obtain ⟨y⟩ : Nonempty Y := by
    obtain ⟨a, -⟩ | ⟨a, -⟩ := hcov (genericPoint P)
    · exact ⟨(AffineSpace PUnit Y ↘ Y) a⟩
    · exact ⟨(AffineSpace PUnit Y ↘ Y) a⟩
  let o : AffineSpace PUnit Y :=
    AffineSpace.homOfVector (𝟙 Y) (fun _ : PUnit => (0 : Γ(Y, ⊤))) y
  have n0 : Nonempty (j0 ''ᵁ (⊤ : (AffineSpace PUnit Y).Opens)) := ⟨⟨j0 o, o, trivial, rfl⟩⟩
  have n1 : Nonempty (j1 ''ᵁ (⊤ : (AffineSpace PUnit Y).Opens)) := ⟨⟨j1 o, o, trivial, rfl⟩⟩
  have hmul := germToFunctionField_mul_eq_one j0 j1 t t hoverlap
  let f : P.functionFieldˣ := ⟨_, _, hmul, (mul_comm _ _).trans hmul⟩
  have hsupp : ∀ (s : Y ⟶ P) [IsClosedImmersion s], (s.ker.support : Set P) = Set.range s := by
    intro s _
    rw [Scheme.Hom.support_ker]
    exact s.isClosedEmbedding.isClosed_range.closure_eq
  have hcomap : ∀ (j : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j] (s : Y ⟶ P)
      [IsClosedImmersion s], s = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j →
        s.ker.comap j = Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}) := by
    intro j _ s hs' e
    subst e
    rw [Stacks.Hilbert.comap_ker_comp_of_isOpenImmersion]
    exact ker_zeroSection_eq_ofIdealTop Y
  have hD : h0.toCartierDivisor - h1.toCartierDivisor = principalCartierDivisor P f := by
    refine cartierDivisor_eq_of_locally_eq fun x => ?_
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hcov x
    · refine toCartierDivisor_sub_restrict_eq j0 t h0 h1 (hcomap j0 s0 hs0) ?_ f rfl a
      rw [hsupp s1, hr0]
      exact disjoint_compl_left
    · obtain ⟨V, hV, h⟩ := toCartierDivisor_sub_restrict_eq j1 t h1 h0 (hcomap j1 s1 hs1)
        (by rw [hsupp s0, hr1]; exact disjoint_compl_left) f⁻¹ rfl a
      refine ⟨V, hV, ?_⟩
      have h2 := congrArg Neg.neg h
      rw [principalCartierDivisor_inv] at h2
      have hneg : ∀ E : CartierDivisor P, (-E) |_ V = -(E |_ V) := fun E =>
        map_neg ((cartierDivisorSheaf P).obj.map (homOfLE le_top).op).hom E
      rw [← hneg, ← hneg, neg_sub, neg_neg] at h2
      exact h2
  have h := CartierDivisor.toLineBundleClass_eq_iff.mpr ⟨f, hD.symm⟩
  rw [h0.toLineBundleClass_toCartierDivisor, h1.toLineBundleClass_toCartierDivisor] at h
  exact inv_injective h

/-- In the two-chart model of the projective line over `Y`, the ideal of the zero section
`s₀` is an effective Cartier divisor, and its dual line bundle is relatively ample for the
proper projection `r : P ⟶ Y`, if `P` is integral. The hypotheses are the two affine-line charts `j₀`, `j₁` of
`P` over `Y`, the two zero sections `s₀`, `s₁` with `sᵢ` the zero section of `jᵢ`, the
complement relations between the charts and the sections, and the overlap clauses of the
model (the product of the two coordinates is one on the overlap). -/
@[blueprint "projective_line_ample"]
theorem exists_projectiveLine_ample {P Y : Scheme.{u}} (r : P ⟶ Y) [IsProper r] [IsIntegral P]
    (j0 j1 : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (hj0 : j0 ≫ r = AffineSpace PUnit Y ↘ Y) (hj1 : j1 ≫ r = AffineSpace PUnit Y ↘ Y)
    (s0 s1 : Y ⟶ P) [IsClosedImmersion s0] [IsClosedImmersion s1]
    (hs0 : s0 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j0)
    (hs1 : s1 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j1)
    (hr0 : Set.range j0 = (Set.range s1)ᶜ) (hr1 : Set.range j1 = (Set.range s0)ᶜ)
    (hoverlap : ∀ (Z : Scheme.{u}) (a b : Z ⟶ AffineSpace PUnit Y), a ≫ j0 = b ≫ j1 →
      a.appTop (AffineSpace.coord Y PUnit.unit) * b.appTop (AffineSpace.coord Y PUnit.unit) = 1) :
    ∃ h : s0.ker.IsEffectiveCartier,
      ((TauCeti.AlgebraicGeometry.LineBundleClass.mk h.toInvertibleSheaf)⁻¹).IsRelativelyAmple r := by
  have h0 : s0.ker.IsEffectiveCartier := isEffectiveCartier_ker_of_affineLine_chart r j0 hj0 s0 hs0
  have h1 : s1.ker.IsEffectiveCartier := isEffectiveCartier_ker_of_affineLine_chart r j1 hj1 s1 hs1
  have hcl := mk_ker_eq_mk_ker_of_two_charts j0 j1 s0 s1 hs0 hs1 hr0 hr1 hoverlap h0 h1
  let M : InvertibleSheaf P := InvertibleSheaf.dual h0.toInvertibleSheaf
  have hM : LineBundleClass.mk M = (LineBundleClass.mk h0.toInvertibleSheaf)⁻¹ :=
    (LineBundleClass.inv_mk _).symm
  have hsupp : ∀ (j : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j] (s : Y ⟶ P)
      [IsClosedImmersion s], Set.range j = (Set.range s)ᶜ → s.ker.support.compl = j.opensRange := by
    intro j _ s _ e
    apply TopologicalSpace.Opens.ext
    refine Eq.trans ?_ e.symm
    refine congrArg compl ?_
    rw [Scheme.Hom.support_ker]
    exact s.isClosedEmbedding.isClosed_range.closure_eq
  obtain ⟨u, hu⟩ := exists_nonvanishingLocus_eq_support_compl h0 M hM
  obtain ⟨v, hv⟩ := exists_nonvanishingLocus_eq_support_compl h1 M (hM.trans (by rw [hcl]))
  rw [hsupp j1 s0 hr1] at hu
  rw [hsupp j0 s1 hr0] at hv
  refine ⟨h0, ?_⟩
  rw [LineBundleClass.isRelativelyAmple_iff]
  intro V hV
  rw [← hM, LineBundleClass.pullback_mk]
  have hVc : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hV.isCompact
  have : CompactSpace (r ⁻¹ᵁ V).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (r ∣_ V)
  let i := (r ⁻¹ᵁ V).ι
  have hpull : ∀ w : Γ(M.obj, ⊤), ((InvertibleSheaf.pullback i).obj M).obj.nonvanishingLocus
      (U := ⊤) (i.pullbackSections M.obj ⊤ w) = i ⁻¹ᵁ M.obj.nonvanishingLocus w := fun w =>
    Scheme.Hom.nonvanishingLocus_pullbackSections i w
  have haff : ∀ (j : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j],
      j ≫ r = AffineSpace PUnit Y ↘ Y → IsAffineOpen (i ⁻¹ᵁ j.opensRange) := by
    intro j _ hj
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion i,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    exact isAffineOpen_opensRange_inf_preimage r j hj V hV
  refine isAmple_of_two_sections _ (i.pullbackSections M.obj ⊤ u) (i.pullbackSections M.obj ⊤ v)
    ?_ ?_ ?_
  · rw [hpull, hu]
    exact haff j1 hj1
  · rw [hpull, hv]
    exact haff j0 hj0
  · rw [hpull, hpull, hu, hv]
    exact Scheme.Hom.preimage_sup_eq_top _ (by
      rw [sup_comm]
      exact opensRange_sup_opensRange_eq_top j0 j1 s0 s1 hs0 hs1 hr0 hr1)

end HodgeAtoms

end
