module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_etale_projective_charts.site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_etale_projective_charts.hyps
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.smooth_etale_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.locally_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)

/-- Étale locally on the base, at a given point, a prestable family becomes
projective (Stacks 0E6F, pointwise). -/
private lemma exists_etale_projective_of_point {S C : Scheme.{0}} (π : C ⟶ S)
    [PrestableFamily π] (s : S) :
    ∃ (U : Scheme.{0}) (a : U ⟶ S) (_ : Etale a) (u : U),
      a u = s ∧ AlgebraicGeometry.IsProjective (pullback.snd π a) := by
  obtain ⟨N, hN, hsN, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := s) (U := (⊤ : S.Opens)) (by trivial)
  haveI : IsAffine N.toScheme := hN
  haveI : PrestableFamily (π ∣_ N) := inferInstance
  haveI : IsProper (π ∣_ N) := inferInstance
  haveI : Flat (π ∣_ N) := inferInstance
  haveI : LocallyOfFinitePresentation (π ∣_ N) := inferInstance
  have hfib : ∀ x : (π ⁻¹ᵁ N).toScheme,
      Stacks.topologicalKrullDimAt ((π ∣_ N).fiber ((π ∣_ N) x)) ((π ∣_ N).asFiber x) ≤ 1 :=
    fun x =>
      (Stacks.topologicalKrullDimAt_le_topologicalKrullDim ((π ∣_ N).asFiber x)).trans
        (TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_fiber_le
          ((π ∣_ N) x))
  haveI : CompactSpace (π ⁻¹ᵁ N).toScheme := by
    haveI : CompactSpace N.toScheme := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (π ∣_ N)
  haveI : QuasiSeparatedSpace (π ⁻¹ᵁ N).toScheme := by
    haveI h1 : IsSeparated (π ∣_ N) := inferInstance
    haveI h2 : IsSeparated (terminal.from N.toScheme) := inferInstance
    haveI hY : Scheme.IsSeparated (π ⁻¹ᵁ N).toScheme := by
      refine ⟨?_⟩
      have hcomp : IsSeparated ((π ∣_ N) ≫ terminal.from N.toScheme) := inferInstance
      have h : terminal.from (π ⁻¹ᵁ N).toScheme = (π ∣_ N) ≫ terminal.from N.toScheme :=
        terminalIsTerminal.hom_ext _ _
      rw [h]
      exact hcomp
    infer_instance
  obtain ⟨U, aN, u, haN, hau, hproj⟩ := nodalEtaleSite (π ∣_ N) hfib ⟨s, hsN⟩
  refine ⟨U, aN ≫ N.ι, inferInstance, u, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, hau]
    rfl
  · have hhc : AlgebraicGeometry.IsProjective (pullback.snd (π ∣_ N) aN) := by
      obtain ⟨n, i, hi, hif⟩ := hproj
      exact ⟨⟨@ProjectiveSpace.Presentation.mk _ _ _ n i hi hif⟩⟩
    have hsq : IsPullback (pullback.fst (π ∣_ N) aN ≫ (π ⁻¹ᵁ N).ι)
        (pullback.snd (π ∣_ N) aN) π (aN ≫ N.ι) :=
      (IsPullback.of_hasPullback (π ∣_ N) aN).paste_horiz (isPullback_morphismRestrict π N).flip
    have hφ : hsq.isoPullback.inv ≫ pullback.snd (π ∣_ N) aN =
        pullback.snd π (aN ≫ N.ι) := hsq.isoPullback_inv_snd
    rw [← hφ]
    exact HodgeAtoms.isProjective_comp_iso hsq.isoPullback.symm hhc

/-- A finite family of smooth schemes over `U`, each with a complex point over `b`, has a
common smooth refinement with such a point. -/
private lemma exists_smooth_common_refinement {U : Scheme.{0}} (sU : U ⟶ B) [LocallyOfFiniteType sU]
    (b : B ⟶ U) (hb : b ≫ sU = 𝟙 B) {ι : Type} [Finite ι] (V : ι → Scheme.{0})
    (p : ∀ i, V i ⟶ U) [∀ i, Smooth (p i)] (x : ∀ i, B ⟶ V i) (hx : ∀ i, x i ≫ p i = b) :
    ∃ (F : Scheme.{0}) (g : F ⟶ U) (_ : Smooth g) (y : B ⟶ F) (_ : y ≫ g = b)
      (q : ∀ i, F ⟶ V i), ∀ i, q i ≫ p i = g := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ (F : Scheme.{0}) (g : F ⟶ U) (_ : Smooth g) (y : B ⟶ F)
      (_ : y ≫ g = b), ∀ i ∈ s, ∃ q : F ⟶ V i, q ≫ p i = g by
    obtain ⟨F, g, hg, y, hy, hq⟩ := h Finset.univ
    choose q hq using fun i => hq i (Finset.mem_univ i)
    exact ⟨F, g, hg, y, hy, q, hq⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨U, 𝟙 U, inferInstance, b, Category.comp_id _, by simp⟩
  | insert j s _ ih =>
    obtain ⟨F, g, hg, y, hy, hq⟩ := ih
    have hyx : y ≫ g = x j ≫ p j := hy.trans (hx j).symm
    refine ⟨pullback g (p j), pullback.fst g (p j) ≫ g, inferInstance,
      pullback.lift y (x j) hyx, (pullback.lift_fst_assoc _ _ _ _).trans hy, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨pullback.snd g (p i), pullback.condition.symm⟩
    · obtain ⟨q, hq⟩ := hq i hi
      exact ⟨pullback.fst g (p j) ≫ q, by rw [Category.assoc, hq]⟩

/-- A complex point of the target of a surjective étale map lifts. -/
private lemma exists_complexPoint_lift_of_etale {U S : Scheme.{0}} (a : U ⟶ S) [Etale a]
    (b : B ⟶ S) (u : U) (hu : a u = b (IsLocalRing.closedPoint ℂ)) :
    ∃ b' : B ⟶ U, b' ≫ a = b := by
  have hne : Nonempty ↥(pullback a b) := by
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := b) u
      (IsLocalRing.closedPoint ℂ) hu
    exact ⟨z⟩
  have : JacobsonSpace ↥(pullback a b) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd a b)
  obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints (X := ↥(pullback a b)) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  refine ⟨pointOfClosedPoint (pullback.snd a b) z hz ≫ pullback.fst a b, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    show pointOfClosedPoint (pullback.snd a b) z hz ≫ pullback.snd a b = 𝟙 B from
      pointOfClosedPoint_comp (pullback.snd a b) z hz]
  exact Category.id_comp _

/-- A point of a smooth complex scheme has an integral affine open neighbourhood. -/
private lemma exists_isAffineOpen_isIntegral_of_smooth {W : Scheme.{0}} (s : W ⟶ B) [Smooth s]
    (w : W) : ∃ N : W.Opens, IsAffineOpen N ∧ w ∈ N ∧ AlgebraicGeometry.IsIntegral N.toScheme := by
  obtain ⟨A, hA, hwA, -⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := (⊤ : W.Opens))
    (by trivial)
  have : IsAffine A.toScheme := hA
  have : LocallyOfFiniteType (A.ι ≫ s) := inferInstance
  have : IsLocallyNoetherian A.toScheme := LocallyOfFiniteType.isLocallyNoetherian (A.ι ≫ s)
  have : CompactSpace A.toScheme := inferInstance
  have : AlgebraicGeometry.IsNoetherian A.toScheme := {}
  obtain ⟨Nset, hNsetOpen, hwNset, hNsetIrr⟩ :=
    Stacks.AlgebraicGeometry.exists_isOpen_isIrreducible_of_smooth (A.ι ≫ s) ⟨w, hwA⟩
  let N : A.toScheme.Opens := ⟨Nset, hNsetOpen⟩
  have hwN : ⟨w, hwA⟩ ∈ N := hwNset
  have hN : IsIrreducible (N : Set A.toScheme) := hNsetIrr
  set N' : W.Opens := A.ι ''ᵁ N with hN'
  have hwN' : w ∈ N' := ⟨⟨w, hwA⟩, hwN, rfl⟩
  obtain ⟨M, hM, hwM, hMN⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := N') hwN'
  refine ⟨M, hM, hwM, ?_⟩
  have hirr : IsIrreducible (N' : Set W) :=
    hN.image A.ι A.ι.continuous.continuousOn
  have : Nonempty M.toScheme := ⟨⟨w, hwM⟩⟩
  have : IrreducibleSpace M.toScheme := by
    have hM' : IsIrreducible (M : Set W) :=
      ⟨⟨w, hwM⟩, hirr.isPreirreducible.open_subset M.isOpen hMN⟩
    exact Subtype.irreducibleSpace hM'
  have : AlgebraicGeometry.IsReduced W := AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth s
  have : AlgebraicGeometry.IsReduced M.toScheme := isReduced_of_isOpenImmersion M.ι
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- After an étale neighbourhood of a complex point of a smooth curve, a prestable family
becomes projective and acquires sections through prescribed smooth open sets of the total
space which meet the fiber. -/
theorem exists_etale_projective_sections_into_opens {S C : Scheme.{0}} (sS : S ⟶ B)
    [SmoothOfRelativeDimension 1 sS] (π : C ⟶ S) [PrestableFamily π] (b : B ⟶ S)
    (hb : b ≫ sS = 𝟙 B) {ι : Type} [Finite ι] (V : ι → C.Opens)
    (hV : ∀ i, Smooth ((V i).ι ≫ π)) (x : ι → (B ⟶ C)) (hx : ∀ i, x i ≫ π = b)
    (hxV : ∀ i, x i (IsLocalRing.closedPoint ℂ) ∈ V i) :
    ∃ (W : Scheme.{0}) (w : W ⟶ S) (_ : Etale w) (_ : IsAffine W)
      (_ : AlgebraicGeometry.IsIntegral W) (b' : B ⟶ W) (_ : b' ≫ w = b)
      (_ : AlgebraicGeometry.IsProjective (pullback.snd π w)) (τ : ι → (W ⟶ C)),
      ∀ i, τ i ≫ π = w ∧ Set.range (τ i) ⊆ V i := by
  obtain ⟨U, a, ha, u, hu, hproj⟩ :=
    exists_etale_projective_of_point π (b (IsLocalRing.closedPoint ℂ))
  have : LocallyOfFiniteType sS := inferInstance
  obtain ⟨b₁, hb₁⟩ := exists_complexPoint_lift_of_etale a b u hu
  let V' : ι → Scheme.{0} := fun i => (pullback.fst π a ⁻¹ᵁ V i).toScheme
  let p : ∀ i, V' i ⟶ U := fun i => (pullback.fst π a ⁻¹ᵁ V i).ι ≫ pullback.snd π a
  have hsq : ∀ i, IsPullback (pullback.fst π a ∣_ V i) (p i) ((V i).ι ≫ π) a := fun i =>
    (isPullback_morphismRestrict (pullback.fst π a) (V i)).paste_vert
      (IsPullback.of_hasPullback π a)
  have : ∀ i, Smooth (p i) := fun i =>
    MorphismProperty.of_isPullback (P := @Smooth) (hsq i) (hV i)
  have hx' : ∀ i, ∃ y : B ⟶ V' i, y ≫ p i = b₁ := by
    intro i
    have hxb : x i ≫ π = b₁ ≫ a := (hx i).trans hb₁.symm
    set z := pullback.lift (x i) b₁ hxb with hz
    have hzV : Set.range z ⊆ Set.range (pullback.fst π a ⁻¹ᵁ V i).ι := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      change pullback.fst π a (z t) ∈ V i
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst,
        Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
      exact hxV i
    refine ⟨IsOpenImmersion.lift (pullback.fst π a ⁻¹ᵁ V i).ι z hzV, ?_⟩
    change _ ≫ (pullback.fst π a ⁻¹ᵁ V i).ι ≫ pullback.snd π a = b₁
    rw [IsOpenImmersion.lift_fac_assoc, pullback.lift_snd]
  choose y hy using hx'
  have hUsm : (b₁ ≫ a ≫ sS) = 𝟙 B := by rw [← Category.assoc, hb₁, hb]
  obtain ⟨F, g, hg, y₀, hy₀, q, hq⟩ :=
    exists_smooth_common_refinement (a ≫ sS) b₁ hUsm V' p y hy
  obtain ⟨W₁, h₁, hh₁, w₁, hw₁, σ, hσ⟩ :=
    HodgeAtoms.Stack.exists_etale_section_of_smooth g (y₀ (IsLocalRing.closedPoint ℂ))
  have hw₁' : h₁ w₁ = b₁ (IsLocalRing.closedPoint ℂ) := by
    rw [hw₁]
    change (y₀ ≫ g) (IsLocalRing.closedPoint ℂ) = _
    rw [hy₀]
  obtain ⟨b₂, hb₂, hb₂w⟩ : ∃ b₂ : B ⟶ W₁, b₂ ≫ h₁ = b₁ ∧ True := by
    obtain ⟨b₂, hb₂⟩ := exists_complexPoint_lift_of_etale h₁ b₁ w₁ hw₁'
    exact ⟨b₂, hb₂, trivial⟩
  have : Smooth sS := SmoothOfRelativeDimension.smooth 1 sS
  have : Smooth (h₁ ≫ a ≫ sS) := inferInstance
  obtain ⟨N, hN, hbN, hNint⟩ :=
    exists_isAffineOpen_isIntegral_of_smooth (h₁ ≫ a ≫ sS) (b₂ (IsLocalRing.closedPoint ℂ))
  have hb₂N : Set.range b₂ ⊆ Set.range N.ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact hbN
  set b' := IsOpenImmersion.lift N.ι b₂ hb₂N with hb'
  have hb'w : b' ≫ (N.ι ≫ h₁ ≫ a) = b := by
    rw [hb', IsOpenImmersion.lift_fac_assoc, ← Category.assoc, hb₂, hb₁]
  refine ⟨N.toScheme, N.ι ≫ h₁ ≫ a, inferInstance, hN, hNint, b', hb'w, ?_,
    fun i => N.ι ≫ σ ≫ q i ≫ (pullback.fst π a ⁻¹ᵁ V i).ι ≫ pullback.fst π a, fun i => ⟨?_, ?_⟩⟩
  · have h1 := (isProjective_pullback_fst (pullback.snd π a) (N.ι ≫ h₁)).1 hproj
    rw [show N.ι ≫ h₁ ≫ a = (N.ι ≫ h₁) ≫ a from (Category.assoc _ _ _).symm,
      ← pullbackLeftPullbackSndIso_inv_snd_snd π a (N.ι ≫ h₁)]
    exact projective_closedImmersion_comp _ _ inferInstance h1
  · simp only [Category.assoc]
    have h2 : (pullback.fst π a ⁻¹ᵁ V i).ι ≫ pullback.fst π a ≫ π = p i ≫ a := by
      rw [pullback.condition]
      exact (Category.assoc _ _ _).symm
    rw [h2, reassoc_of% (hq i), reassoc_of% hσ]
  · rintro _ ⟨t, rfl⟩
    have h3 : (N.ι ≫ σ ≫ q i ≫ (pullback.fst π a ⁻¹ᵁ V i).ι ≫ pullback.fst π a) t =
        (pullback.fst π a ∣_ V i ≫ (V i).ι) ((N.ι ≫ σ ≫ q i) t) := by
      rw [morphismRestrict_ι]
      rfl
    rw [h3]
    exact ((pullback.fst π a ∣_ V i) ((N.ι ≫ σ ≫ q i) t)).2
end HodgeAtoms
