module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.contraction_into_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.smooth_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_stability
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Hironaka.Scheme.BlowUp.InvertibleSheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- `exists_zeroSection_end`, recording also that the piece covers the part of the affine line
which lies over the complement of the centre. -/
theorem exists_zeroSection_end_covering {Y X₁ W : Scheme.{0}} (y : Y ⟶ 𝐒) (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f) [IsProper f] (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w)
    [ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]
    [ModObj 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))]
    [IsModHom 𝐆 (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
      Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]
    (hinvY : (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap
              (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) =
        (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left))
    (hcoordY : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop
          (AffineSpace.coord Y PUnit.unit) =
        (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (AffineSpace.coord Y PUnit.unit))
    (hoverY : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ (AffineSpace PUnit Y ↘ Y) =
        (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (AffineSpace PUnit Y ↘ Y))
    {A : Over 𝐒} (j : 𝐆 ⟶ A) (z : 𝟙_ (Over 𝐒) ⟶ A) (τ : Γ(A.left, ⊤))
    (hz : z.left.appTop τ = 0)
    (hj : j.left.appTop τ = rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
    (hcov : Set.range j.left ∪ Set.range z.left = Set.univ) :
    ∃ (L : Over 𝐒) (_ : ModObj 𝐆 L)
      (k : L ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) (p : L ⟶ Over.mk (f ≫ y))
      (s : Over.mk (f ≫ y) ⟶ L) (c : A ⊗ L ⟶ L),
      IsOpenImmersion k.left ∧ IsModHom 𝐆 k ∧ Smooth p.left ∧
      p.left ≫ f = k.left ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ∧
      (s ≫ k).left ≫ w = AffineSpace.homOfVector f (fun _ => 0) ∧
      IsClosedImmersion (s ≫ k).left ∧ s ≫ p = 𝟙 _ ∧
      γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p ∧ (𝐆 ◁ s) ≫ γ[𝐆, L] = snd 𝐆 _ ≫ s ∧
      j ▷ L ≫ c = γ[𝐆, L] ∧ ((λ_ L).inv ≫ z ▷ L) ≫ c = p ≫ s ∧
      (∀ x : X₁, ∃ (D : X₁.Opens) (e : (p.left ⁻¹ᵁ D).toScheme ≅ AffineSpace PUnit D.toScheme),
        IsAffineOpen D ∧ x ∈ D ∧
        e.hom ≫ (AffineSpace PUnit D.toScheme ↘ D.toScheme) = p.left ∣_ D ∧
        (∃ (actD : ModObj 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)))
          (iD : Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom) ⟶ L),
          iD.left = (p.left ⁻¹ᵁ D).ι ∧
          (letI := actD;
            γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)] ≫ iD = (𝐆 ◁ iD) ≫ γ[𝐆, L]) ∧
          (letI := actD;
            (γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)]).left.appTop
                (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit))
              = (fst 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom))).left.appTop
                  (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
                * (snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom))).left.appTop
                  (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)))) ∧
        ∀ (q : L.left) (hq : q ∈ p.left ⁻¹ᵁ D),
          q ∈ Set.range s.left ↔
            (⟨q, hq⟩ : (p.left ⁻¹ᵁ D).toScheme)
              ∉ (p.left ⁻¹ᵁ D).toScheme.basicOpen
                (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit))) ∧
      ∀ a : AffineSpace PUnit Y, (AffineSpace PUnit Y ↘ Y) a ∉ J.support →
        a ∈ Set.range (k.left ≫ w) := by
  let WW : Over 𝐒 := Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)
  let AA : Over 𝐒 := Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)
  let ww : WW ⟶ AA := Over.homMk w rfl
  have heq : γ[𝐆, WW] ≫ ww = (𝐆 ◁ ww) ≫ γ[𝐆, AA] := IsModHom.smul_hom
  have heql : (γ[𝐆, WW]).left ≫ w = (𝐆 ◁ ww).left ≫ (γ[𝐆, AA]).left :=
    congrArg CommaMorphism.left heq
  have hsndl : (𝐆 ◁ ww).left ≫ (snd 𝐆 AA).left = (snd 𝐆 WW).left ≫ w :=
    congrArg CommaMorphism.left (whiskerLeft_snd 𝐆 ww)
  have hoverW : (γ[𝐆, WW]).left ≫ w ≫ (AffineSpace PUnit Y ↘ Y) =
      (snd 𝐆 WW).left ≫ w ≫ (AffineSpace PUnit Y ↘ Y) := by
    rw [reassoc_of% heql, hoverY, reassoc_of% hsndl]
  have hcoordW := weight_one_pullback ww _ hcoordY
  obtain ⟨sW, hsW, -⟩ := exists_zeroSectionLift J f hf w hw
  obtain ⟨W0, p, s0, hp, hgen, hs0, hs0p, hmax⟩ := exists_zeroSectionOpen J f hf w hw sW hsW
  have hclosed0 := isClosedImmersion_zeroSectionOpen J f hf w hw W0 p s0 hp hgen hs0p
  have hclosed := isClosedImmersion_zeroSection J f hf w hw sW hsW W0 s0 hs0 hclosed0
  obtain ⟨act0, hk, hpinv, hsfix⟩ := zeroSectionOpen_stable y J f hf w hw inferInstance inferInstance
    heq hinvY hcoordY hoverY W0 p s0 sW hsW hp hgen hs0 hs0p hmax
  let L : Over 𝐒 := Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)
  let : ModObj 𝐆 L := act0
  let k : L ⟶ WW := Over.homMk W0.ι rfl
  have hkm : IsModHom 𝐆 k := ⟨hk⟩
  have hko : IsOpenImmersion k.left := inferInstanceAs (IsOpenImmersion W0.ι)
  let X : Over 𝐒 := Over.mk (f ≫ y)
  let pp : L ⟶ X := Over.homMk p (by
    change p ≫ f ≫ y = W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y
    rw [reassoc_of% hp])
  have hs0w : s0 ≫ W0.ι ≫ w = AffineSpace.homOfVector f (fun _ => 0) := by
    rw [reassoc_of% hs0, hsW]
  let ss : X ⟶ L := Over.homMk s0 (by
    change s0 ≫ W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y = f ≫ y
    rw [reassoc_of% hs0w, AffineSpace.homOfVector_over_assoc])
  have hsk : (ss ≫ k).left = sW := hs0
  have hcoordL : (γ[𝐆, L]).left.appTop ((W0.ι ≫ w).appTop (AffineSpace.coord Y PUnit.unit)) =
      (fst 𝐆 L).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 L).left.appTop ((W0.ι ≫ w).appTop (AffineSpace.coord Y PUnit.unit)) := by
    have : IsModHom 𝐆 (k ≫ ww) := inferInstance
    exact weight_one_pullback (k ≫ ww) _ hcoordY
  obtain ⟨c, hc, hc0, -⟩ := exists_contraction y J w hw j z τ hz hoverW
    (by
      have h1 : ((fst 𝐆 WW) ≫ j).left.appTop τ =
          (fst 𝐆 WW).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) := by
        rw [← hj, Over.comp_left, Scheme.Hom.comp_appTop]
        rfl
      have h2 : ∀ m : (𝐆 ⊗ WW).left ⟶ W, (m ≫ w).appTop (AffineSpace.coord Y PUnit.unit) =
          m.appTop (w.appTop (AffineSpace.coord Y PUnit.unit)) := by
        intro m
        rw [Scheme.Hom.comp_appTop]
        rfl
      refine (h2 _).trans (hcoordW.trans ?_)
      rw [h1]
      exact congrArg _ (h2 _).symm)
    W0.ι hgen
    (by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hw.admissible.comap_of_flat W0.ι)
    p sW (by rw [hsW]; simp)
    (by rw [reassoc_of% hsW, AffineSpace.homOfVector_over, hp])
  obtain ⟨c', -, hc1, hc2⟩ := exists_contraction_into_open k j z hcov c hc pp ss
    (Over.OverMorphism.ext (by
      refine hc0.trans ?_
      change p ≫ sW = p ≫ s0 ≫ W0.ι
      rw [hs0]))
  have hcover : ∀ a : AffineSpace PUnit Y, (AffineSpace PUnit Y ↘ Y) a ∉ J.support →
      a ∈ Set.range (k.left ≫ w) := by
    intro a ha
    have htriv : ∀ {T : Scheme} (g : T ⟶ AffineSpace PUnit Y)
        (_ : ∀ t, (AffineSpace PUnit Y ↘ Y) (g t) ∉ J.support)
        (I : (AffineSpace PUnit Y).IdealSheafData)
        (_ : (I.support : Set (AffineSpace PUnit Y)) ⊆
          (J.comap (AffineSpace PUnit Y ↘ Y)).support), I.comap g = ⊤ := by
      intro T g hg I hI
      refine (Scheme.IdealSheafData.support_eq_bot_iff _).mp ?_
      rw [Scheme.IdealSheafData.support_comap]
      refine le_antisymm (fun t ht => ?_) bot_le
      have h := hI ht
      rw [Scheme.IdealSheafData.support_comap] at h
      exact (hg t h).elim
    have hsup : ∀ K : (AffineSpace PUnit Y).IdealSheafData,
        ((J.comap (AffineSpace PUnit Y ↘ Y) ⊔ K).support : Set (AffineSpace PUnit Y)) ⊆
          (J.comap (AffineSpace PUnit Y ↘ Y)).support := fun K =>
      Scheme.IdealSheafData.support_antitone le_sup_left
    let V0 : Y.Opens := J.support.compl
    let O : (AffineSpace PUnit Y).Opens := (AffineSpace PUnit Y ↘ Y) ⁻¹ᵁ V0
    have hO : ∀ t : O.toScheme, (AffineSpace PUnit Y ↘ Y) (O.ι t) ∉ J.support := fun t => t.2
    have hadm : ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap O.ι = ⊤ := htriv O.ι hO _ (hsup _)
    obtain ⟨g, hg⟩ := hw.exists_lift O.ι (by
      rw [hadm]
      exact Scheme.IdealSheafData.isInvertible_top)
    let x : W := g ⟨a, ha⟩
    have hx : w x = a := congrArg (fun q : O.toScheme ⟶ AffineSpace PUnit Y => q ⟨a, ha⟩) hg
    have hW' : ∀ t : (w ⁻¹ᵁ O).toScheme,
        (AffineSpace PUnit Y ↘ Y) (((w ⁻¹ᵁ O).ι ≫ w) t) ∉ J.support := fun t => t.2
    have hle : w ⁻¹ᵁ O ≤ W0 := by
      refine hmax _ ?_
      rw [htriv _ hW' _ (subset_refl _), htriv _ hW' _ (hsup _)]
    have hxW0 : x ∈ W0 := hle (show w x ∈ O by rw [hx]; exact ha)
    exact ⟨⟨x, hxW0⟩, hx⟩
  refine ⟨L, act0, k, pp, ss, c', hko, hkm, smooth_zeroSectionOpen_projection J f hf w hw W0 p hp hgen,
    hp, ?_, ?_, Over.OverMorphism.ext hs0p, Over.OverMorphism.ext hpinv,
    Over.OverMorphism.ext hsfix, hc1, hc2, ?_, hcover⟩
  · rw [hsk, hsW]
  · rw [hsk]; exact hclosed
  · exact exists_zeroSectionOpen_chart y J f hf w hw W0 p hp hgen hmax s0 hs0w hs0p hpinv hcoordL

/-- Let `W` be the blow-up of the ideal `J + (t)` on the affine line over `Y`, with the lift of the
scaling action. The blow-up `X₁` of `J` embeds in `W` as a fixed closed subscheme with an invariant
open neighbourhood `L` that is a line bundle over `X₁`: the torus scales the fibre coordinates with
weight one, and the action extends to the affine line, contracting `L` to the zero section. -/
@[blueprint "zero_section_end"]
theorem exists_zeroSection_end {Y X₁ W : Scheme.{0}} (y : Y ⟶ 𝐒) (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f) [IsProper f] (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w)
    [ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]
    [ModObj 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))]
    [IsModHom 𝐆 (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
      Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]
    (hinvY : (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap
              (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left) =
        (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left))
    (hcoordY : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop
          (AffineSpace.coord Y PUnit.unit) =
        (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (AffineSpace.coord Y PUnit.unit))
    (hoverY : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ (AffineSpace PUnit Y ↘ Y) =
        (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (AffineSpace PUnit Y ↘ Y))
    {A : Over 𝐒} (j : 𝐆 ⟶ A) (z : 𝟙_ (Over 𝐒) ⟶ A) (τ : Γ(A.left, ⊤))
    (hz : z.left.appTop τ = 0)
    (hj : j.left.appTop τ = rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
    (hcov : Set.range j.left ∪ Set.range z.left = Set.univ) :
    ∃ (L : Over 𝐒) (_ : ModObj 𝐆 L)
      (k : L ⟶ Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) (p : L ⟶ Over.mk (f ≫ y))
      (s : Over.mk (f ≫ y) ⟶ L) (c : A ⊗ L ⟶ L),
      IsOpenImmersion k.left ∧ IsModHom 𝐆 k ∧ Smooth p.left ∧
      p.left ≫ f = k.left ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ∧
      (s ≫ k).left ≫ w = AffineSpace.homOfVector f (fun _ => 0) ∧
      IsClosedImmersion (s ≫ k).left ∧ s ≫ p = 𝟙 _ ∧
      γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p ∧ (𝐆 ◁ s) ≫ γ[𝐆, L] = snd 𝐆 _ ≫ s ∧
      j ▷ L ≫ c = γ[𝐆, L] ∧ ((λ_ L).inv ≫ z ▷ L) ≫ c = p ≫ s ∧
      ∀ x : X₁, ∃ (D : X₁.Opens) (e : (p.left ⁻¹ᵁ D).toScheme ≅ AffineSpace PUnit D.toScheme),
        IsAffineOpen D ∧ x ∈ D ∧
        e.hom ≫ (AffineSpace PUnit D.toScheme ↘ D.toScheme) = p.left ∣_ D ∧
        (∃ (actD : ModObj 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)))
          (iD : Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom) ⟶ L),
          iD.left = (p.left ⁻¹ᵁ D).ι ∧
          (letI := actD;
            γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)] ≫ iD = (𝐆 ◁ iD) ≫ γ[𝐆, L]) ∧
          (letI := actD;
            (γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)]).left.appTop
                (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit))
              = (fst 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom))).left.appTop
                  (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
                * (snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom))).left.appTop
                  (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)))) ∧
        ∀ (q : L.left) (hq : q ∈ p.left ⁻¹ᵁ D),
          q ∈ Set.range s.left ↔
            (⟨q, hq⟩ : (p.left ⁻¹ᵁ D).toScheme)
              ∉ (p.left ⁻¹ᵁ D).toScheme.basicOpen
                (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)) := by
  obtain ⟨L, actL, k, p, s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
    exists_zeroSection_end_covering y J f hf w hw hinvY hcoordY hoverY j z τ hz hj hcov
  exact ⟨L, actL, k, p, s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end HodgeAtoms
