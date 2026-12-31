module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.fibre_smooth_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.etale_sections_into_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.genus_zero_two_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.section_degree_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.section_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.map_to_line_of_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_sum
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api.markedMapPull_isPullback_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_public.isProjective_pullback_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- After an étale base change shrinking to an affine integral smooth curve neighbourhood
of a lift of `b₀`, over which the total curve is projective, the pulled-back total curve
admits, for each component `v` of the fiber over the lifted point, a morphism to the
projective line whose pullback of `O(1)` has Euler degree `1` on the component `v` and
`0` on every other component. -/
@[blueprint "maps_to_line_for_components"]
theorem exists_etale_maps_to_projectiveLine_degreeMatrix
    (Y S : Over B)
    [AlgebraicGeometry.IsIntegral S.left] [QuasiCompact S.hom]
    [SmoothOfRelativeDimension 1 S.hom] [IsAffine S.left]
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (b₀ : ComplexPoint S) :
    ∃ (S' : Over B) (_ : AlgebraicGeometry.IsIntegral S'.left) (_ : QuasiCompact S'.hom)
      (_ : SmoothOfRelativeDimension 1 S'.hom) (_ : IsAffine S'.left)
      (a : S' ⟶ S) (_ : Etale a.left) (b₀' : ComplexPoint S') (_ : Point.map a b₀' = b₀)
      (_ : IsProjective (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase))
      (h : ∀ v : complexFiberComponents Y n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀',
        Over.mk ((((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase) ≫ S'.hom) ⟶ P),
      ∀ (p' : ComplexFiberParametrization Y n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀')
        (v : complexFiberComponents Y n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀'),
        letI : (ℙ(Fin 2; B)).Over B := ⟨ProjectiveSpace.toBase (Fin 2) B⟩
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            ((((p'.iso v).hom : (P).left ⟶ _) ≫
              ((pullback (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                  b₀'.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                (p'.component v)).ι ≫
              (pullback (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                  b₀'.left).fromGenericPointScheme.fromNormalization ≫
              pullback.fst (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                b₀'.left) ≫ (h v).left)).obj projectiveLineO1) = 1) ∧
        ∀ w : complexFiberComponents Y n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀', w ≠ v →
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            ((((p'.iso w).hom : (P).left ⟶ _) ≫
              ((pullback (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                  b₀'.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                (p'.component w)).ι ≫
              (pullback (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                  b₀'.left).fromGenericPointScheme.fromNormalization ≫
              pullback.fst (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                b₀'.left) ≫ (h v).left)).obj projectiveLineO1) = 0 := by
  classical
  have : IsLocallyNoetherian (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))
  have : CompactSpace ↥(Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left :=
    inferInstanceAs (CompactSpace ↥(Spec (CommRingCat.of ℂ)))
  have hb0 : b₀.left ≫ S.hom = 𝟙 B := Over.w b₀
  have : IsClosedImmersion b₀.left := by
    have : IsClosedImmersion (b₀.left ≫ S.hom) := by
      rw [hb0]
      exact inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of ℂ))))
    exact IsClosedImmersion.of_comp b₀.left S.hom
  have : PrestableFamily ξ.of.obj.curve.toBase := inferInstance
  have : Finite (irreducibleComponents ↥(pullback ξ.of.obj.curve.toBase b₀.left)) := by
    have : PrestableFamily (pullback.snd ξ.of.obj.curve.toBase b₀.left) :=
      inferInstanceAs (PrestableFamily (pullback.snd ξ.of.obj.curve.toBase b₀.left))
    have : IsLocallyNoetherian (pullback ξ.of.obj.curve.toBase b₀.left) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd ξ.of.obj.curve.toBase b₀.left)
    have : CompactSpace ↥(pullback ξ.of.obj.curve.toBase b₀.left) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.snd ξ.of.obj.curve.toBase b₀.left)
    have : AlgebraicGeometry.IsNoetherian (pullback ξ.of.obj.curve.toBase b₀.left) := {}
    exact finite_irreducibleComponents_of_isNoetherian
  choose V x hVsm hxπ hxV hdisj using
    fun i : irreducibleComponents ↥(pullback ξ.of.obj.curve.toBase b₀.left) =>
      exists_smooth_point_on_fiber_component ξ.of.obj.curve.toBase b₀.left i.1 i.2
  obtain ⟨W, w, hwet, hWaff, hWint, b', hb', hproj, τ, hτ⟩ :=
    exists_etale_projective_sections_into_opens S.hom ξ.of.obj.curve.toBase b₀.left hb0
      V hVsm x hxπ hxV
  let a1 : Over.mk (w ≫ S.hom) ⟶ S := Over.homMk w rfl
  obtain ⟨X, p, r1, hr1, hpre, hg0⟩ : ∃ (X : Scheme.{0}) (p : X ⟶ W)
      (r1 : X ⟶ ξ.of.obj.curve.total), IsPullback r1 p ξ.of.obj.curve.toBase w ∧
      PrestableFamily p ∧ Stack.GenusZero p := by
    obtain ⟨r1, hr1⟩ := Stack.markedMapPull_exists_isPullback_curve Y.hom n a1 ξ
    exact ⟨_, _, r1, hr1, inferInstance, ((Stack.markedMapPull Y.hom n a1).obj ξ).of.property⟩
  have hσex : ∀ i, ∃ σ : W ⟶ X, σ ≫ r1 = τ i ∧ σ ≫ p = 𝟙 W := fun i =>
    have h : τ i ≫ ξ.of.obj.curve.toBase = 𝟙 W ≫ w := by rw [Category.id_comp]; exact (hτ i).1
    ⟨hr1.lift (τ i) (𝟙 W) h, hr1.lift_fst _ _ h, hr1.lift_snd _ _ h⟩
  choose σ hσr hσp using hσex
  have hσc : ∀ i, IsClosedImmersion (σ i) := fun i => by
    have : IsClosedImmersion (σ i ≫ p) := by rw [hσp i]; infer_instance
    exact IsClosedImmersion.of_comp (σ i) p
  have hVsl : ∀ i, V i ≤ ξ.of.obj.curve.toBase.smoothLocus := fun i => by
    have := hVsm i
    exact (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus ξ.of.obj.curve.toBase (V i)).1 this
  have hpsl : p.smoothLocus = r1 ⁻¹ᵁ ξ.of.obj.curve.toBase.smoothLocus :=
    Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hr1
      (Or.inl inferInstance)
  have hUsm : ∀ i, SmoothOfRelativeDimension 1 ((r1 ⁻¹ᵁ V i).ι ≫ p) := fun i => by
    have hle : r1 ⁻¹ᵁ V i ≤ p.smoothLocus := by
      rw [hpsl]
      exact fun z hz => hVsl i hz
    have h1 : SmoothOfRelativeDimension 1 (p.smoothLocus.ι ≫ p) := inferInstance
    have h2 := IsZariskiLocalAtSource.comp h1 (X.homOfLE hle)
    rwa [← Category.assoc, X.homOfLE_ι] at h2
  have hU : ∀ i, Set.range (σ i) ⊆ (r1 ⁻¹ᵁ V i : Set X) := by
    rintro i _ ⟨t, rfl⟩
    change r1 (σ i t) ∈ V i
    rw [← Scheme.Hom.comp_apply, hσr i]
    exact (hτ i).2 ⟨t, rfl⟩
  have hI : ∀ i, (Scheme.Hom.ker (σ i)).IsEffectiveCartier := fun i => by
    have := hUsm i
    have := hσc i
    exact (Scheme.Hom.isRelativeEffectiveCartier_ker_of_comp_eq_id (σ i) (hσp i)
      (r1 ⁻¹ᵁ V i) (hU i)).isEffectiveCartier
  let L : irreducibleComponents ↥(pullback ξ.of.obj.curve.toBase b₀.left) → InvertibleSheaf X :=
    fun i => (hI i).toInvertibleSheaf.dual
  let y0 : W := b' (IsLocalRing.closedPoint ℂ)
  have hsec : ∀ i, ∃ T : W.Opens, IsAffineOpen T ∧ y0 ∈ T ∧
      ∃ t : Fin 2 → Γ((L i).obj, p ⁻¹ᵁ T), ∀ y ∈ p ⁻¹ᵁ T,
        ∃ j, y ∈ (L i).obj.nonvanishingLocus (t j) := fun i =>
    exists_isAffineOpen_two_generating_sections p hg0 (L i) (fun K _ _ s => by
      have := hUsm i
      exact sectionLineBundle_fiber_degrees p (σ i) (hσp i) (hσc i) _ (hU i) (hI i) K s) y0
  choose T hTaff hyT t ht using hsec
  obtain ⟨T', hT'aff, hyT', hT'sub⟩ : ∃ T' : W.Opens, IsAffineOpen T' ∧ y0 ∈ T' ∧
      ∀ i, T' ≤ T i := by
    obtain ⟨T', h1, h2, h3⟩ := exists_isAffineOpen_mem_and_subset (x := y0)
      (U := ⟨⋂ i, (T i : Set W), isOpen_iInter_of_finite fun i => (T i).isOpen⟩)
      (Set.mem_iInter.2 hyT)
    exact ⟨T', h1, h2, fun i z hz => Set.mem_iInter.1 (h3 hz) i⟩
  have : IsAffine T'.toScheme := hT'aff
  have : Nonempty T'.toScheme := ⟨⟨y0, hyT'⟩⟩
  have : AlgebraicGeometry.IsIntegral T'.toScheme := isIntegral_of_isOpenImmersion T'.ι
  let S' : Over B := Over.mk (T'.ι ≫ w ≫ S.hom)
  have hsm : SmoothOfRelativeDimension 1 (w ≫ S.hom) := by
    have := smoothOfRelativeDimension_comp (n := 0) (m := 1) w S.hom
    simpa using this
  have h1 : SmoothOfRelativeDimension 1 S'.hom :=
    IsZariskiLocalAtSource.comp hsm T'.ι
  have h2 : QuasiCompact S'.hom := by
    change QuasiCompact (T'.ι ≫ w ≫ S.hom)
    infer_instance
  let a : S' ⟶ S := Over.homMk (T'.ι ≫ w) (Category.assoc _ _ _)
  have h3 : Etale a.left := by
    change Etale (T'.ι ≫ w)
    infer_instance
  have hrange : Set.range b' ⊆ Set.range T'.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ), Scheme.Opens.range_ι]
    exact hyT'
  let b'' : B ⟶ T'.toScheme := IsOpenImmersion.lift T'.ι b' hrange
  have hb'' : b'' ≫ T'.ι = b' := IsOpenImmersion.lift_fac _ _ _
  have hb3 : b'' ≫ T'.ι ≫ w = b₀.left := by rw [← Category.assoc, hb'', hb']
  have hb4 : b'' ≫ T'.ι ≫ w ≫ S.hom = 𝟙 B := by
    rw [← hb0, ← hb3, Category.assoc, Category.assoc]
  let b0' : ComplexPoint S' := Over.homMk b'' hb4
  have hmap : Point.map a b0' = b₀ := Over.OverMorphism.ext hb3
  obtain ⟨r', hr'⟩ := Stack.markedMapPull_exists_isPullback_curve Y.hom n a ξ
  refine ⟨S', ‹AlgebraicGeometry.IsIntegral T'.toScheme›, h2, h1, ‹IsAffine T'.toScheme›, a, h3,
    b0', hmap, ?_⟩
  generalize (Stack.markedMapPull Y.hom n a).obj ξ = ξ' at r' hr' ⊢
  have hr'' : IsPullback r' ξ'.of.obj.curve.toBase ξ.of.obj.curve.toBase (T'.ι ≫ w) := hr'
  have hrw : r' ≫ ξ.of.obj.curve.toBase =
      (show ξ'.of.obj.curve.total ⟶ T'.toScheme from ξ'.of.obj.curve.toBase) ≫ T'.ι ≫ w :=
    hr''.w
  obtain ⟨p', hp'⟩ : ∃ p' : ξ'.of.obj.curve.total ⟶ T'.toScheme, p' = ξ'.of.obj.curve.toBase :=
    ⟨_, rfl⟩
  have hr3 : IsPullback r' p' ξ.of.obj.curve.toBase (T'.ι ≫ w) := by subst hp'; exact hr''
  have hrw' : r' ≫ ξ.of.obj.curve.toBase = (p' ≫ T'.ι) ≫ w := by
    rw [hr3.w, Category.assoc]
  obtain ⟨r, hrr1, hrp⟩ : ∃ r : ξ'.of.obj.curve.total ⟶ X, r ≫ r1 = r' ∧ r ≫ p = p' ≫ T'.ι :=
    ⟨hr1.lift r' (p' ≫ T'.ι) hrw', hr1.lift_fst _ _ hrw', hr1.lift_snd _ _ hrw'⟩
  have hr : IsPullback r p' p T'.ι :=
    IsPullback.of_right (h₁₂ := r1) (h₂₂ := w) (v₁₃ := ξ.of.obj.curve.toBase)
      (by rw [hrr1]; exact hr3) hrp hr1
  have hprojp' : AlgebraicGeometry.IsProjective p' := by
    have hP : IsPullback (r ≫ hr1.isoPullback.hom) p'
        (pullback.snd ξ.of.obj.curve.toBase w) T'.ι := by
      have h := hr.paste_horiz (IsPullback.of_horiz_isIso (fst := hr1.isoPullback.hom) (snd := p)
        (f := pullback.snd ξ.of.obj.curve.toBase w) (g := 𝟙 W)
        ⟨by rw [Category.comp_id, IsPullback.isoPullback_hom_snd]⟩)
      rwa [Category.comp_id] at h
    rw [← hP.isoPullback_hom_snd]
    exact projective_closedImmersion_comp _ _ inferInstance (isProjective_pullback_snd _ hproj)
  refine ⟨by subst hp'; exact hprojp', ?_⟩
  have hmaps : ∀ i, ∃ g : ξ'.of.obj.curve.total ⟶ (P).left, g ≫ (P).hom = p' ≫ S'.hom ∧
      LineBundleClass.pullback g (LineBundleClass.mk projectiveLineO1) =
        LineBundleClass.pullback r (LineBundleClass.mk (L i)) := by
    intro i
    obtain ⟨M, hM⟩ : ∃ M : InvertibleSheaf ξ'.of.obj.curve.total,
        M = (InvertibleSheaf.pullback r).obj (L i) := ⟨_, rfl⟩
    have hMo : M.obj = (Scheme.Modules.pullback r).obj (L i).obj := by
      rw [hM]
      exact InvertibleSheaf.pullback_obj_obj _ _
    have hle : (⊤ : ξ'.of.obj.curve.total.Opens) ≤ r ⁻¹ᵁ (p ⁻¹ᵁ T i) := by
      intro z _
      change p (r z) ∈ T i
      rw [← Scheme.Hom.comp_apply, hrp, Scheme.Hom.comp_apply]
      exact hT'sub i (p' z).2
    have hcov : ∃ s : Fin 2 → Γ((Scheme.Modules.pullback r).obj (L i).obj, ⊤),
        ∀ z, ∃ j, z ∈ ((Scheme.Modules.pullback r).obj (L i).obj).nonvanishingLocus (s j) := by
      refine ⟨fun j => r.pullbackSectionsLE (L i).obj (p ⁻¹ᵁ T i) ⊤ hle (t i j), fun z => ?_⟩
      obtain ⟨j, hj⟩ := ht i (r z) (hle (show z ∈ (⊤ : ξ'.of.obj.curve.total.Opens) from trivial))
      refine ⟨j, ?_⟩
      rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
      exact ⟨trivial, hj⟩
    have hcov' : ∃ s : Fin 2 → Γ(M.obj, ⊤), ∀ z, ∃ j, z ∈ M.obj.nonvanishingLocus (s j) := by
      obtain ⟨Mo, hMp⟩ := M
      change Mo = (Scheme.Modules.pullback r).obj (L i).obj at hMo
      subst hMo
      exact hcov
    obtain ⟨s, hs⟩ := hcov'
    obtain ⟨g, hg, hc⟩ :=
      exists_map_to_projectiveLine_of_two_sections _ (p' ≫ S'.hom) M s hs
    exact ⟨g, hg, hc.trans ((congrArg LineBundleClass.mk hM).trans
      (LineBundleClass.pullback_mk r (L i)).symm)⟩
  choose g hgP hgc using hmaps
  have hpaste : IsPullback (pullback.fst p' b0'.left ≫ r') (pullback.snd p' b0'.left)
      ξ.of.obj.curve.toBase b₀.left := by
    have h := (IsPullback.of_hasPullback p' b0'.left).paste_horiz hr3
    have hb : b0'.left ≫ T'.ι ≫ w = b₀.left := hb3
    rwa [hb] at h
  have hzmem : ∀ v : irreducibleComponents ↥(pullback p' b0'.left),
      hpaste.isoPullback.hom '' v.1 ∈
        irreducibleComponents ↥(pullback ξ.of.obj.curve.toBase b₀.left) := by
    intro v
    have h : hpaste.isoPullback.hom '' v.1 = hpaste.isoPullback.inv ⁻¹' v.1 :=
      (Scheme.homeoOfIso hpaste.isoPullback).image_eq_preimage_symm v.1
    rw [h]
    refine preimage_mem_irreducibleComponents v.2 hpaste.isoPullback.inv.isOpenEmbedding ?_
    obtain ⟨y, hy⟩ := v.2.1.nonempty
    exact ⟨y, hy, hpaste.isoPullback.hom y, by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl⟩
  subst hp'
  refine ⟨fun v => Over.homMk (g ⟨_, hzmem v⟩) (hgP ⟨_, hzmem v⟩), fun pr v => ?_⟩
  letI : (ℙ(Fin 2; B)).Over B := ⟨ProjectiveSpace.toBase (Fin 2) B⟩
  have hdeg : ∀ (Z : Scheme.{0}) [Z.Over (Spec (.of ℂ))] (i) (c : Z ⟶ ξ'.of.obj.curve.total),
      InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback (c ≫ g i)).obj projectiveLineO1) =
        InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback (c ≫ r)).obj (L i)) := by
    intro Z _ i c
    rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, hgc i]
  let c : complexFiberComponents Y n ξ' b0' → ((P).left ⟶ ξ'.of.obj.curve.total) := fun w =>
    (pr.iso w).hom ≫
      ((pullback ξ'.of.obj.curve.toBase
          b0'.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
        (pr.component w)).ι ≫
      (pullback ξ'.of.obj.curve.toBase b0'.left).fromGenericPointScheme.fromNormalization ≫
      pullback.fst ξ'.of.obj.curve.toBase b0'.left
  have hzero : ∀ v w : complexFiberComponents Y n ξ' b0', w ≠ v →
      InvertibleSheaf.eulerDegree ℂ
        ((InvertibleSheaf.pullback (c w ≫ g ⟨_, hzmem v⟩)).obj projectiveLineO1) = 0 := by
    intro v w hw
    rw [hdeg]
    have hne : hpaste.isoPullback.hom '' w.1 ≠ hpaste.isoPullback.hom '' v.1 := fun h =>
      hw (Subtype.ext (Set.image_injective.2
        (Scheme.homeoOfIso hpaste.isoPullback).injective h))
    have hdisj' : Disjoint (Set.range (c w ≫ r)) (Set.range (σ ⟨_, hzmem v⟩)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, rfl⟩ ⟨s, hs⟩
      obtain ⟨q, hq, hcq⟩ : ∃ q : ↥(pullback ξ'.of.obj.curve.toBase b0'.left), q ∈ w.1 ∧
          c w y = pullback.fst ξ'.of.obj.curve.toBase b0'.left q := by
        refine ⟨(pullback ξ'.of.obj.curve.toBase
          b0'.left).fromGenericPointScheme.fromNormalization
            (((pullback ξ'.of.obj.curve.toBase
              b0'.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                (pr.component w)).ι ((pr.iso w).hom y)), ?_, rfl⟩
        rw [← pr.closure_image w]
        exact subset_closure ⟨_, Hironaka.Resolution.mem_of_mem_irreducibleComponentOpen
          ((pr.iso w).hom y).2, rfl⟩
      have h1 : r1 ((c w ≫ r) y) = pullback.fst ξ.of.obj.curve.toBase b₀.left
          (hpaste.isoPullback.hom q) := by
        rw [← Scheme.Hom.comp_apply, Category.assoc, hrr1, Scheme.Hom.comp_apply, hcq,
          ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpaste.isoPullback_hom_fst]
      have h2 : r1 (σ ⟨_, hzmem v⟩ s) = τ ⟨_, hzmem v⟩ s := by
        rw [← Scheme.Hom.comp_apply, hσr]
      rw [← hs, h2] at h1
      exact hdisj ⟨_, hzmem v⟩ _ (hzmem w) hne (hpaste.isoPullback.hom q) ⟨q, hq, rfl⟩
        (h1 ▸ (hτ ⟨_, hzmem v⟩).2 ⟨s, rfl⟩)
    have : AlgebraicGeometry.IsIntegral (P).left :=
      TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
    exact eulerDegree_pullback_dual_ker_section_eq_zero_of_disjoint p (σ ⟨_, hzmem v⟩)
      (hσp _) (hσc _) (hI _) ℂ (X := (P).left) (c w ≫ r)
      (fun h => Set.disjoint_left.1 hdisj' (Set.mem_range_self _) h) hdisj'
  have hone : InvertibleSheaf.eulerDegree ℂ
      ((InvertibleSheaf.pullback (c v ≫ g ⟨_, hzmem v⟩)).obj projectiveLineO1) = 1 := by
    have : IsAffine S'.left := ‹IsAffine T'.toScheme›
    have : AlgebraicGeometry.IsIntegral S'.left := ‹AlgebraicGeometry.IsIntegral T'.toScheme›
    have : QuasiCompact S'.hom := h2
    have : SmoothOfRelativeDimension 1 S'.hom := h1
    have hsum := sum_eulerDegree_eq_fiberEulerDegree (projectiveLineO1 := projectiveLineO1)
      n ξ' b0' pr
      (Over.homMk (g ⟨_, hzmem v⟩) (hgP ⟨_, hzmem v⟩))
    have hsingle := (Finset.sum_eq_single (s := Finset.univ) (f := fun u =>
        InvertibleSheaf.eulerDegree ℂ
          ((InvertibleSheaf.pullback (c u ≫ g ⟨_, hzmem v⟩)).obj projectiveLineO1)) v
      (fun u _ hu => hzero v u hu) (fun h => (h (Finset.mem_univ _)).elim)).symm.trans hsum
    refine hsingle.trans ?_
    letI : (pullback ξ'.of.obj.curve.toBase b0'.left).Over (Spec (.of ℂ)) :=
      ⟨pullback.snd ξ'.of.obj.curve.toBase b0'.left⟩
    simp only [HilbertGraph.fiberEulerDegree, Over.homMk_left]
    refine (hdeg _ _ _).trans ?_
    have hpaste2 : IsPullback (pullback.fst ξ'.of.obj.curve.toBase b0'.left ≫ r)
        (pullback.snd ξ'.of.obj.curve.toBase b0'.left) p b' := by
      have h := (IsPullback.of_hasPullback ξ'.of.obj.curve.toBase b0'.left).paste_horiz hr
      have hb : b0'.left ≫ T'.ι = b' := hb''
      rwa [hb] at h
    letI : (pullback p b').Over (Spec (.of ℂ)) := ⟨pullback.snd p b'⟩
    rw [← hpaste2.isoPullback_hom_fst, ← LineBundleClass.eulerDegree_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_comp,
      LineBundleClass.eulerDegree_pullback_of_isIso (k := ℂ) hpaste2.isoPullback.hom
        hpaste2.isoPullback_hom_snd,
      LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
    have := hUsm ⟨_, hzmem v⟩
    exact (sectionLineBundle_fiber_degrees p (σ ⟨_, hzmem v⟩) (hσp _) (hσc _) _ (hU _)
      (hI _) ℂ b').1
  exact ⟨hone, fun w hw => hzero v w hw⟩
end HodgeAtoms
