module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_heights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition
public import Hironaka.Scheme.BlowUpSequence.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Basic.Complex.Basic

public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- The scheme-theoretic preimage of `W` is isomorphic to `W` over the target when the
projection from the fibre product is an isomorphism. -/
theorem exists_center_iso {A Y : Scheme.{u}} (f : A ⟶ Y) (W : Y.IdealSheafData)
    (C : A.IdealSheafData) (hC : C = W.comap f) (h : IsIso (pullback.snd f W.subschemeι)) :
    ∃ e : C.subscheme ≅ W.subscheme, e.hom ≫ W.subschemeι = C.subschemeι ≫ f := by
  subst hC
  refine ⟨W.comapIso f ≪≫ asIso (pullback.snd f W.subschemeι), ?_⟩
  rw [Iso.trans_hom, asIso_hom, Category.assoc, ← pullback.condition, ← Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]

/-- A center of a blowup sequence that is the preimage of a component disjoint from the earlier
components has the codimension of that component. -/
theorem center_codimension {Y : Scheme.{u}} (S : Y.BlowUpSequence)
    (Zc : Fin S.length → Y.IdealSheafData)
    (hblow : ∀ i, IsBlowUp (S.center i) (S.step i))
    (hcenter : ∀ i, S.center i = (Zc i).comap (S.stageMap i.castSucc))
    (hiso : ∀ i, IsIso (pullback.snd (S.stageMap i.castSucc) (Zc i).subschemeι))
    (hdisj : Pairwise fun i j => Disjoint ((Zc i).support : Set Y) ((Zc j).support : Set Y))
    (i : Fin S.length)
    (hgap : ∀ z : (Zc i).subscheme, ∃ m r : ℕ, 2 ≤ r ∧ (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight ((Zc i).subschemeι z)) :
    ∃ e : (S.center i).subscheme ≅ (Zc i).subscheme,
      e.hom ≫ (Zc i).subschemeι = (S.center i).subschemeι ≫ S.stageMap i.castSucc ∧
      ∀ z : (S.center i).subscheme, ∃ m r : ℕ, 2 ≤ r ∧ (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight ((S.center i).subschemeι z) := by
  obtain ⟨e, he⟩ := exists_center_iso _ _ _ (hcenter i) (hiso i)
  refine ⟨e, he, fun z => ?_⟩
  obtain ⟨m, r, hr, hm, hmr⟩ := hgap (e.hom z)
  have himg : S.stageMap i.castSucc ((S.center i).subschemeι z) =
      (Zc i).subschemeι (e.hom z) := by
    have h := congr($he z)
    simpa using h.symm
  have hmem : (Zc i).subschemeι (e.hom z) ∈ ((Zc i).support : Set Y) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨_, rfl⟩
  have havoid : ∀ l : Fin S.length, l.castSucc < i.castSucc →
      S.stageMap i.castSucc ((S.center i).subschemeι z) ∉ ((Zc l).support : Set Y) := by
    intro l hl hmem'
    have hne : l ≠ i := fun h => by
      subst h
      exact lt_irrefl _ hl
    exact Set.disjoint_left.mp (hdisj hne) hmem' (himg ▸ hmem)
  have hstalk := isIso_stalkMap_stageMap S Zc hblow hcenter i.castSucc _ havoid
  refine ⟨m, r, hr, by rw [hm, coheight_iso], ?_⟩
  rw [hmr, ← himg, coheight_eq_of_isIso_stalkMap _ _ hstalk]

/-- A blowup sequence of length zero has an isomorphism as composite. -/
theorem isIso_composite_of_length_eq_zero {X : Scheme.{u}} (S : X.BlowUpSequence)
    (h : S.length = 0) : IsIso S.composite := by
  cases S with
  | nil X => exact inferInstanceAs (IsIso (𝟙 X))
  | cons X D rest => simp [Scheme.BlowUpSequence.length] at h

/-- Each partial composite of a sequence of projective blowups, followed by a projective morphism
to a noetherian scheme, is projective. -/
theorem stageMap_comp_projective {Y T : Scheme.{u}} [AlgebraicGeometry.IsNoetherian T] (g : Y ⟶ T)
    [IsGrothendieckProjective g] (S : Y.BlowUpSequence)
    (hstep : ∀ j, IsGrothendieckProjective (S.step j)) (i : Fin (S.length + 1)) :
    IsGrothendieckProjective (S.stageMap i ≫ g) := by
  induction i using Fin.induction with
  | zero =>
    have := isIso_stageMap_zero S
    exact IsGrothendieckProjective.isIso_comp _ _
  | succ i ih =>
    rw [stageMap_succ, Category.assoc]
    have := hstep i
    exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2
      (S.step i) (S.stageMap i.castSucc ≫ g)

/-- A smooth irreducible proper closed subscheme whose generic point has codimension one has an
invertible ideal sheaf. -/
theorem isInvertible_of_codimension_one (Y : Scheme.{0}) [AlgebraicGeometry.IsNoetherian Y] [ConnectedSpace Y]
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) [Smooth f] (W : Y.IdealSheafData)
    [Smooth (W.subschemeι ≫ f)] [IrreducibleSpace W.subscheme]
    (hW : W.supportSet ≠ Set.univ)
    (h1 : Order.coheight (W.subschemeι (genericPoint W.subscheme)) = 1) : W.IsInvertible :=
  (HodgeAtoms.codimension_one_blowup_isomorphism Y f W hW fun U p hp => by
    rw [height_minimalPrime_eq W U p hp, h1]).1

/-- The image of a connected component of a closed subscheme is the connected component in its
support. -/
theorem image_connectedComponent_subscheme {Y : Scheme.{u}} (W : Y.IdealSheafData)
    (x : W.subscheme) :
    W.subschemeι '' connectedComponent x =
      connectedComponentIn (W.support : Set Y) (W.subschemeι x) := by
  have hemb : Topology.IsEmbedding W.subschemeι := W.subschemeι.isClosedEmbedding.isEmbedding
  have hrange : Set.range W.subschemeι = (W.support : Set Y) := W.range_subschemeι
  have hmem : W.subschemeι x ∈ (W.support : Set Y) := hrange ▸ Set.mem_range_self x
  apply Set.Subset.antisymm
  · refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponent.image _ W.subschemeι.continuous.continuousOn)
      ⟨x, mem_connectedComponent, rfl⟩ ?_
    rintro _ ⟨y, -, rfl⟩
    exact hrange ▸ Set.mem_range_self y
  · have hsub : connectedComponentIn (W.support : Set Y) (W.subschemeι x) ⊆
        Set.range W.subschemeι := hrange ▸ connectedComponentIn_subset _ _
    have himage := Set.image_preimage_eq_of_subset hsub
    rw [← himage]
    refine Set.image_mono (IsPreconnected.subset_connectedComponent ?_ ?_)
    · apply hemb.isInducing.isPreconnected_image.mp
      rw [himage]
      exact isPreconnected_connectedComponentIn
    · exact mem_connectedComponentIn hmem

/-- The blowup of a smooth connected projective complex variety along a smooth center that is
presented as the composite of a blowup sequence inherits the conclusions of the reduction. -/
theorem blowUp_conclusion (Y : Scheme.{0}) [Y.Over (Spec (CommRingCat.of ℂ))]
    [AlgebraicGeometry.IsIntegral Y] [ConnectedSpace Y]
    [IsProper (Y ↘ Spec (CommRingCat.of ℂ))]
    [IsGrothendieckProjective (Y ↘ Spec (CommRingCat.of ℂ))]
    [Smooth (Y ↘ Spec (CommRingCat.of ℂ))]
    (Z : Y.IdealSheafData)
    [Smooth (Z.subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ))]
    (hproper : Z ≠ ⊥) (S : Y.BlowUpSequence) (hZ : IsBlowUp Z S.composite) :
    (∃ e : S.last ≅ Z.blowUp, e.hom ≫ Z.blowUpπ = S.composite) ∧
      AlgebraicGeometry.IsIntegral Z.blowUp ∧
      ConnectedSpace Z.blowUp ∧
      IsProper (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      Smooth (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      IsGrothendieckProjective Z.blowUpπ ∧
      IsGrothendieckProjective (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      (S.length = 0 → IsIso Z.blowUpπ) := by
  have : TopologicalSpace.NoetherianSpace Y :=
    Hironaka.Resolution.noetherianSpace_of_field (Y ↘ Spec (CommRingCat.of ℂ))
  obtain ⟨hint, -, -, hprop, hsm, hproj, -⟩ := canonical_blowup_data Y Z hproper
  obtain ⟨e, he, -⟩ := hZ.exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp Z)
  refine ⟨⟨e, he⟩, hint, inferInstance, hprop, hsm, hproj, ?_, fun h0 => ?_⟩
  · exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2
      Z.blowUpπ (Y ↘ Spec (CommRingCat.of ℂ))
  · have := isIso_composite_of_length_eq_zero S h0
    have hπ : Z.blowUpπ = e.inv ≫ S.composite := by rw [← he]; simp
    rw [hπ]
    infer_instance

end HodgeAtoms
