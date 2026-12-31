module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.affine_line_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_two_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.second_chart_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity
import TauCeti.AlgebraicGeometry.Blowup.Modification
import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
import Hironaka.Scheme.ProjectiveBundle.Proper
import Hironaka.Scheme.Smooth.ExceptionalBaseChange
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- `exists_twoEnded_blowUp`, recording also that the first piece covers the part of the first\nchart which lies over the complement of the centre. -/
theorem exists_twoEnded_blowUp_covering {Y X₁ P : Scheme.{0}} (y : Y ⟶ 𝐒) [IsIntegral Y] [IsLocallyNoetherian P]
    [IsIntegral P] (J : Y.IdealSheafData) (f : X₁ ⟶ Y) (hf : IsBlowUp J f) [IsProper f] (r : P ⟶ Y)
    [ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))] [ModObj 𝐆 (Over.mk (r ≫ y))]
    [IsIntegral (𝐆 ⊗ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y) : Over 𝐒).left]
    (hcoord : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop
          (AffineSpace.coord Y PUnit.unit) =
        (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (AffineSpace.coord Y PUnit.unit))
    (hoverA : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ (AffineSpace PUnit Y ↘ Y) =
        (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (AffineSpace PUnit Y ↘ Y))
    (j0 j1 : Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (r ≫ y)) [IsModHom 𝐆 j0]
    [IsOpenImmersion j0.left] [IsOpenImmersion j1.left]
    (hj0 : j0.left ≫ r = AffineSpace PUnit Y ↘ Y) (hj1 : j1.left ≫ r = AffineSpace PUnit Y ↘ Y)
    (hinv : (γ[𝐆, Over.mk (r ≫ y)]).left ≫ r = (snd 𝐆 (Over.mk (r ≫ y))).left ≫ r)
    (t0 t1 : Over.mk y ⟶ Over.mk (r ≫ y)) [IsClosedImmersion t0.left] [IsClosedImmersion t1.left]
    (ht0 : t0.left = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j0.left)
    (ht1 : t1.left = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j1.left)
    (hfix0 : (𝐆 ◁ t0) ≫ γ[𝐆, Over.mk (r ≫ y)] = snd 𝐆 (Over.mk y) ≫ t0)
    (hfix1 : (𝐆 ◁ t1) ≫ γ[𝐆, Over.mk (r ≫ y)] = snd 𝐆 (Over.mk y) ≫ t1)
    (hr1 : Set.range j1.left = (Set.range t0.left)ᶜ)
    (hrel : ∀ (Z : Scheme.{0}) (a b : Z ⟶ AffineSpace PUnit Y), a ≫ j0.left = b ≫ j1.left →
      a.appTop (AffineSpace.coord Y PUnit.unit) * b.appTop (AffineSpace.coord Y PUnit.unit) = 1)
    (hex : ∀ (Z : Scheme.{0}) (a : Z ⟶ AffineSpace PUnit Y),
      IsUnit (a.appTop (AffineSpace.coord Y PUnit.unit)) →
        ∃ b : Z ⟶ AffineSpace PUnit Y, b ≫ j1.left = a ≫ j0.left)
    {A : Over 𝐒} (j : Bool → (𝐆 ⟶ A)) (z : 𝟙_ (Over 𝐒) ⟶ A) (τ : Γ(A.left, ⊤))
    (hz : z.left.appTop τ = 0)
    (hjf : (j false).left.appTop τ = rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
    (hjt : (j true).left.appTop τ * rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 = 1)
    (hcov : Set.range (j false).left ∪ Set.range z.left = Set.univ) :
    ∃ (W : Over 𝐒) (_ : ModObj 𝐆 W) (ρ : W ⟶ Over.mk (r ≫ y)),
      IsIntegral W.left ∧ IsGrothendieckProjective ρ.left ∧ IsModHom 𝐆 ρ ∧
      (∃ (L : Over 𝐒) (_ : ModObj 𝐆 L) (k : L ⟶ W) (p : L ⟶ Over.mk (f ≫ y))
        (s : Over.mk (f ≫ y) ⟶ L) (c : A ⊗ L ⟶ L),
        IsOpenImmersion k.left ∧ IsModHom 𝐆 k ∧ Smooth p.left ∧
        p.left ≫ f = (k ≫ ρ).left ≫ r ∧ (s ≫ k ≫ ρ).left = f ≫ t0.left ∧
        IsClosedImmersion (s ≫ k).left ∧ s ≫ p = 𝟙 _ ∧
        γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p ∧ (𝐆 ◁ s) ≫ γ[𝐆, L] = snd 𝐆 _ ≫ s ∧
        j false ▷ L ≫ c = γ[𝐆, L] ∧ ((λ_ L).inv ≫ z ▷ L) ≫ c = p ≫ s ∧
        Set.range (k ≫ ρ).left ⊆ Set.range j0.left ∧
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
          j0.left a ∈ Set.range (k ≫ ρ).left) ∧
      ∃ (L : Over 𝐒) (_ : ModObj 𝐆 L) (i : L.left ≅ AffineSpace PUnit Y)
        (k : L ⟶ W) (p : L ⟶ Over.mk y) (s : Over.mk y ⟶ L) (c : A ⊗ L ⟶ L),
        IsOpenImmersion k.left ∧ IsModHom 𝐆 k ∧ p.left = i.hom ≫ (AffineSpace PUnit Y ↘ Y) ∧
        s.left ≫ i.hom = AffineSpace.homOfVector (𝟙 Y) (fun _ => 0) ∧
        IsPullback k.left i.hom ρ.left j1.left ∧
        IsClosedImmersion (s ≫ k).left ∧ s ≫ p = 𝟙 _ ∧
        γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p ∧ (𝐆 ◁ s) ≫ γ[𝐆, L] = snd 𝐆 _ ≫ s ∧
        j true ▷ L ≫ c = γ[𝐆, L] ∧ ((λ_ L).inv ≫ z ▷ L) ≫ c = p ≫ s ∧
        (γ[𝐆, L]).left.appTop (i.hom.appTop (AffineSpace.coord Y PUnit.unit)) *
            (fst 𝐆 L).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) =
          (snd 𝐆 L).left.appTop (i.hom.appTop (AffineSpace.coord Y PUnit.unit)) := by
  let AA : Over 𝐒 := Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)
  let PP : Over 𝐒 := Over.mk (r ≫ y)
  have : Flat 𝐆.hom := flat_of_field 𝐆.hom
  have hYne : Nonempty Y := inferInstance
  have hcov' : Set.range j0.left ∪ Set.range j1.left = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ Set.range t0.left
    · obtain ⟨q, rfl⟩ := hx
      rw [ht0]
      exact Or.inl ⟨_, rfl⟩
    · rw [hr1]
      exact Or.inr hx
  have ht0r : t0.left ≫ r = 𝟙 Y := by
    rw [ht0, Category.assoc, hj0]
    exact AffineSpace.homOfVector_over _ _
  obtain ⟨hc0, hc1, hcinv, -⟩ := projectiveLine_center y r j0.left j1.left hj0 t0.left ht0r ht0 hr1 𝐆
    hinv (fun s hs => by
      obtain rfl : s = t0 := Over.OverMorphism.ext hs
      exact hfix0) J
  set I : P.IdealSheafData := J.comap r ⊔ t0.left.ker with hI
  obtain ⟨W, W₀, ρ, w, k0, k1, hρ, hw, H0, H1, ho0, ho1, hR0, hR1, hRc⟩ :=
    exists_blowUp_two_charts I j0.left j1.left hcov' hc1
  rw [hc0] at hw
  obtain ⟨actW, hρm⟩ := exists_modObj_blowUp (G := 𝐆) (X := PP) I ρ hρ hcinv
  let WW : Over 𝐒 := Over.mk (ρ ≫ PP.hom)
  let ρρ : WW ⟶ PP := Over.homMk ρ rfl
  have hIne : I.support ≠ ⊤ := by
    intro htop
    have h1 := Scheme.IdealSheafData.support_comap I j1.left
    rw [hc1, htop, Scheme.IdealSheafData.support_top] at h1
    have h2 : AffineSpace.homOfVector (𝟙 Y) (fun _ : PUnit => (0 : Γ(Y, ⊤)))
        (Classical.arbitrary Y) ∈ (⊥ : TopologicalSpace.Closeds (AffineSpace PUnit Y)) := by
      rw [h1]
      trivial
    exact h2
  have hWint : IsIntegral W := by
    obtain ⟨e, -⟩ := exists_iso_blowup_of_isBlowUp hρ
    have h1 : IsIntegral I.blowup := Scheme.IdealSheafData.isIntegral_blowup hIne
    have h2 : Nonempty W := ⟨e.inv (Classical.arbitrary _)⟩
    exact isIntegral_of_isOpenImmersion e.hom
  have hproj : IsGrothendieckProjective ρ := relative_rees_blowup_isGrothendieckProjective I ρ hρ
  refine ⟨WW, actW, ρρ, hWint, hproj, hρm, ?_, ?_⟩
  · have hinvA : (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap (γ[𝐆, AA]).left) =
        (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y))).comap (snd 𝐆 AA).left) := by
      have e1 : (γ[𝐆, AA]).left ≫ j0.left = (𝐆 ◁ j0).left ≫ (γ[𝐆, PP]).left :=
        congrArg CommaMorphism.left (IsModHom.smul_hom (f := j0) : γ[𝐆, AA] ≫ j0 = _)
      have e2 : (𝐆 ◁ j0).left ≫ (snd 𝐆 PP).left = (snd 𝐆 AA).left ≫ j0.left :=
        congrArg CommaMorphism.left (whiskerLeft_snd 𝐆 j0)
      rw [← hc0, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1, ← e2,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hcinv]
    obtain ⟨act0, hwm⟩ := exists_modObj_blowUp (G := 𝐆) (X := AA) _ w hw hinvA
    let : ModObj 𝐆 (Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)) := act0
    have : IsModHom 𝐆 (Over.homMk w rfl : Over.mk (w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y) ⟶
      Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)) := hwm
    let W0 : Over 𝐒 := Over.mk (w ≫ AA.hom)
    let ww : W0 ⟶ AA := Over.homMk w rfl
    let kk : W0 ⟶ WW := Over.homMk k0 (by
      change k0 ≫ ρ ≫ PP.hom = w ≫ AA.hom
      rw [reassoc_of% H0.w, Over.w j0])
    have hkk : kk ≫ ρρ = ww ≫ j0 := Over.OverMorphism.ext H0.w
    have hkm : IsModHom 𝐆 kk := by
      have : IsModHom 𝐆 (kk ≫ ρρ) := by rw [hkk]; infer_instance
      have : Flat kk.left := inferInstanceAs (Flat k0)
      exact isModHom_of_comp_blowUp kk ρρ I hρ hcinv
    obtain ⟨L, actL, k, p, s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hcover⟩ :=
      exists_zeroSection_end_covering y J f hf w hw hinvA hcoord hoverA (j false) z τ hz hjf hcov
    have hL : ((k ≫ kk) ≫ ρρ).left = k.left ≫ w ≫ j0.left := by
      rw [Category.assoc, hkk]; rfl
    have hS : (s ≫ (k ≫ kk) ≫ ρρ).left = f ≫ t0.left := by
      have e1 : (s ≫ (k ≫ kk) ≫ ρρ).left = ((s ≫ k).left ≫ w) ≫ j0.left := by
        rw [Over.comp_left, hL, Over.comp_left, Category.assoc, Category.assoc]
      have e2 : f ≫ AffineSpace.homOfVector (𝟙 Y) (0 : PUnit.{1} → Γ(Y, ⊤)) =
          AffineSpace.homOfVector f (fun _ => 0) := by
        rw [AffineSpace.comp_homOfVector, Category.comp_id]
        congr 1
        funext i
        exact map_zero _
      rw [e1, h5, ht0, ← e2, Category.assoc]
    have hsep : IsSeparated ρ := inferInstance
    refine ⟨L, actL, k ≫ kk, p, s, c, ?_, inferInstance, h3, ?_, ?_, ?_, h7, h8, h9, h10, h11, ?_, h12, ?_⟩
    · exact inferInstanceAs (IsOpenImmersion (k.left ≫ k0))
    · rw [hL, h4, Category.assoc, Category.assoc, hj0]
    · exact hS
    · have e1 : (s ≫ k ≫ kk).left ≫ ρ = f ≫ t0.left := hS
      have : IsProper ((s ≫ k ≫ kk).left ≫ ρ) := by rw [e1]; infer_instance
      have : IsProper (s ≫ k ≫ kk).left := IsProper.of_comp (s ≫ k ≫ kk).left ρ
      have e2 : (s ≫ k ≫ kk).left = (s ≫ k).left ≫ k0 := by
        rw [← Category.assoc]; rfl
      have : Mono (s ≫ k ≫ kk).left := by rw [e2]; infer_instance
      exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨‹_›, ‹_›⟩
    · rw [hL]
      rintro _ ⟨q, rfl⟩
      exact ⟨w (k.left q), rfl⟩
    · intro a ha
      obtain ⟨b, hb⟩ := hcover a ha
      refine ⟨b, ?_⟩
      rw [hL]
      exact congrArg j0.left hb
  · obtain ⟨act1, hj1m, hover1, hw1⟩ := exists_secondChart_action y r hcoord j0 j1 hj0 hj1 hinv t0
      hfix0 hr1 hrel hex
    let L : Over 𝐒 := AA
    let : ModObj 𝐆 L := act1
    obtain ⟨c, p, s, hp, hs, hsp, hc, hcz⟩ := exists_affineLine_contraction y hover1 _ hw1 (j true) z
      τ hz hjt
    let kk : L ⟶ WW := Over.homMk k1 (by
      change k1 ≫ ρ ≫ PP.hom = AA.hom
      rw [reassoc_of% H1.w, Over.w j1])
    have hkk : kk ≫ ρρ = j1 := Over.OverMorphism.ext (H1.w.trans (Category.id_comp _))
    have hkm : IsModHom 𝐆 kk := by
      have : IsModHom 𝐆 (kk ≫ ρρ) := by rw [hkk]; exact hj1m
      have : Flat kk.left := inferInstanceAs (Flat k1)
      exact isModHom_of_comp_blowUp kk ρρ I hρ hcinv
    have hsj : (s ≫ j1).left = t1.left := by rw [Over.comp_left, hs, ht1]; rfl
    have hsj' : s ≫ j1 = t1 := Over.OverMorphism.ext hsj
    have hsep : IsSeparated ρ := inferInstance
    refine ⟨L, act1, Iso.refl _, kk, p, s, c, ho1, hkm, ?_, ?_, H1, ?_, hsp, ?_, ?_, hc, hcz, ?_⟩
    · rw [hp]; exact (Category.id_comp _).symm
    · rw [hs]; exact Category.comp_id _
    · have e1 : (s ≫ kk).left ≫ ρ = t1.left := by
        have e2 : (s ≫ kk) ≫ ρρ = s ≫ j1 := by rw [Category.assoc, hkk]
        exact (congrArg CommaMorphism.left e2).trans hsj
      have : IsClosedImmersion ((s ≫ kk).left ≫ ρ) := by rw [e1]; infer_instance
      exact IsClosedImmersion.of_comp (s ≫ kk).left ρ
    · apply Over.OverMorphism.ext
      rw [Over.comp_left, Over.comp_left, hp]
      exact hover1
    · apply Over.OverMorphism.ext
      rw [← cancel_mono j1.left]
      have e2 : γ[𝐆, L] ≫ j1 = (𝐆 ◁ j1) ≫ γ[𝐆, PP] := hj1m.smul_hom
      have e1 : ((𝐆 ◁ s) ≫ γ[𝐆, L]) ≫ j1 = (snd 𝐆 _ ≫ s) ≫ j1 := by
        rw [Category.assoc, e2, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hsj', hfix1,
          Category.assoc, hsj']
      exact congrArg CommaMorphism.left e1
    · have e : (Iso.refl L.left).hom.appTop (AffineSpace.coord Y PUnit.unit) =
          AffineSpace.coord Y PUnit.unit :=
        congrArg (fun k => k.hom (AffineSpace.coord Y PUnit.unit))
          (Scheme.Hom.id_appTop (X := AffineSpace PUnit Y))
      rw [e]
      exact hw1

/-- The blow-up `W` of the projective line over `Y` along the ideal `J` on the zero section has two
ends: an invariant open line bundle over the blow-up `X₁` of `J`, on which the torus acts with weight
one, and an invariant open affine line over `Y`, on which it acts with weight minus one. -/
@[blueprint "two_ended_blowup"]
theorem exists_twoEnded_blowUp {Y X₁ P : Scheme.{0}} (y : Y ⟶ 𝐒) [IsIntegral Y] [IsLocallyNoetherian P]
    [IsIntegral P] (J : Y.IdealSheafData) (f : X₁ ⟶ Y) (hf : IsBlowUp J f) [IsProper f] (r : P ⟶ Y)
    [ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))] [ModObj 𝐆 (Over.mk (r ≫ y))]
    [IsIntegral (𝐆 ⊗ Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y) : Over 𝐒).left]
    (hcoord : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop
          (AffineSpace.coord Y PUnit.unit) =
        (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (AffineSpace.coord Y PUnit.unit))
    (hoverA : (γ[𝐆, Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ (AffineSpace PUnit Y ↘ Y) =
        (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ (AffineSpace PUnit Y ↘ Y))
    (j0 j1 : Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (r ≫ y)) [IsModHom 𝐆 j0]
    [IsOpenImmersion j0.left] [IsOpenImmersion j1.left]
    (hj0 : j0.left ≫ r = AffineSpace PUnit Y ↘ Y) (hj1 : j1.left ≫ r = AffineSpace PUnit Y ↘ Y)
    (hinv : (γ[𝐆, Over.mk (r ≫ y)]).left ≫ r = (snd 𝐆 (Over.mk (r ≫ y))).left ≫ r)
    (t0 t1 : Over.mk y ⟶ Over.mk (r ≫ y)) [IsClosedImmersion t0.left] [IsClosedImmersion t1.left]
    (ht0 : t0.left = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j0.left)
    (ht1 : t1.left = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j1.left)
    (hfix0 : (𝐆 ◁ t0) ≫ γ[𝐆, Over.mk (r ≫ y)] = snd 𝐆 (Over.mk y) ≫ t0)
    (hfix1 : (𝐆 ◁ t1) ≫ γ[𝐆, Over.mk (r ≫ y)] = snd 𝐆 (Over.mk y) ≫ t1)
    (hr1 : Set.range j1.left = (Set.range t0.left)ᶜ)
    (hrel : ∀ (Z : Scheme.{0}) (a b : Z ⟶ AffineSpace PUnit Y), a ≫ j0.left = b ≫ j1.left →
      a.appTop (AffineSpace.coord Y PUnit.unit) * b.appTop (AffineSpace.coord Y PUnit.unit) = 1)
    (hex : ∀ (Z : Scheme.{0}) (a : Z ⟶ AffineSpace PUnit Y),
      IsUnit (a.appTop (AffineSpace.coord Y PUnit.unit)) →
        ∃ b : Z ⟶ AffineSpace PUnit Y, b ≫ j1.left = a ≫ j0.left)
    {A : Over 𝐒} (j : Bool → (𝐆 ⟶ A)) (z : 𝟙_ (Over 𝐒) ⟶ A) (τ : Γ(A.left, ⊤))
    (hz : z.left.appTop τ = 0)
    (hjf : (j false).left.appTop τ = rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
    (hjt : (j true).left.appTop τ * rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 = 1)
    (hcov : Set.range (j false).left ∪ Set.range z.left = Set.univ) :
    ∃ (W : Over 𝐒) (_ : ModObj 𝐆 W) (ρ : W ⟶ Over.mk (r ≫ y)),
      IsIntegral W.left ∧ IsGrothendieckProjective ρ.left ∧ IsModHom 𝐆 ρ ∧
      (∃ (L : Over 𝐒) (_ : ModObj 𝐆 L) (k : L ⟶ W) (p : L ⟶ Over.mk (f ≫ y))
        (s : Over.mk (f ≫ y) ⟶ L) (c : A ⊗ L ⟶ L),
        IsOpenImmersion k.left ∧ IsModHom 𝐆 k ∧ Smooth p.left ∧
        p.left ≫ f = (k ≫ ρ).left ≫ r ∧ (s ≫ k ≫ ρ).left = f ≫ t0.left ∧
        IsClosedImmersion (s ≫ k).left ∧ s ≫ p = 𝟙 _ ∧
        γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p ∧ (𝐆 ◁ s) ≫ γ[𝐆, L] = snd 𝐆 _ ≫ s ∧
        j false ▷ L ≫ c = γ[𝐆, L] ∧ ((λ_ L).inv ≫ z ▷ L) ≫ c = p ≫ s ∧
        Set.range (k ≫ ρ).left ⊆ Set.range j0.left ∧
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
                  (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit))) ∧
      ∃ (L : Over 𝐒) (_ : ModObj 𝐆 L) (i : L.left ≅ AffineSpace PUnit Y)
        (k : L ⟶ W) (p : L ⟶ Over.mk y) (s : Over.mk y ⟶ L) (c : A ⊗ L ⟶ L),
        IsOpenImmersion k.left ∧ IsModHom 𝐆 k ∧ p.left = i.hom ≫ (AffineSpace PUnit Y ↘ Y) ∧
        s.left ≫ i.hom = AffineSpace.homOfVector (𝟙 Y) (fun _ => 0) ∧
        IsPullback k.left i.hom ρ.left j1.left ∧
        IsClosedImmersion (s ≫ k).left ∧ s ≫ p = 𝟙 _ ∧
        γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p ∧ (𝐆 ◁ s) ≫ γ[𝐆, L] = snd 𝐆 _ ≫ s ∧
        j true ▷ L ≫ c = γ[𝐆, L] ∧ ((λ_ L).inv ≫ z ▷ L) ≫ c = p ≫ s ∧
        (γ[𝐆, L]).left.appTop (i.hom.appTop (AffineSpace.coord Y PUnit.unit)) *
            (fst 𝐆 L).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) =
          (snd 𝐆 L).left.appTop (i.hom.appTop (AffineSpace.coord Y PUnit.unit)) := by
  obtain ⟨W, actW, ρ, hWint, hproj, hρm,
      ⟨L0, actL0, k0, p0, s0, c0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -⟩,
      h1⟩ :=
    exists_twoEnded_blowUp_covering y J f hf r hcoord hoverA j0 j1 hj0 hj1 hinv t0 t1 ht0 ht1
      hfix0 hfix1 hr1 hrel hex j z τ hz hjf hjt hcov
  exact ⟨W, actW, ρ, hWint, hproj, hρm,
    ⟨L0, actL0, k0, p0, s0, c0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, h1⟩

end HodgeAtoms
