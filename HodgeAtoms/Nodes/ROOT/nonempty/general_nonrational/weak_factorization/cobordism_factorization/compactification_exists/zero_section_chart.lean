module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.chart_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.line_bundle_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.principal_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.smooth_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.modObjRestrict_invariantOpen
import Hironaka.Scheme.BlowUp.FlatBaseChange
import StacksFrontier.AlgebraicGeometry.Divisors.PrincipalSlice

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- The image of the zero section of the affine line over `D` is the set of points at which the
coordinate is not a unit. -/
theorem mem_range_zeroSection_iff (D : Scheme.{u}) (x : AffineSpace PUnit.{u + 1} D) :
    x ∈ Set.range (AffineSpace.homOfVector (𝟙 D) (fun _ : PUnit => (0 : Γ(D, ⊤)))) ↔
      x ∉ (AffineSpace PUnit D).basicOpen (AffineSpace.coord D PUnit.unit) := by
  let s := AffineSpace.homOfVector (𝟙 D) (fun _ : PUnit.{u + 1} => (0 : Γ(D, ⊤)))
  have hs : s ≫ (AffineSpace PUnit D ↘ D) = 𝟙 D := AffineSpace.homOfVector_over _ _
  have h1 : IsClosedImmersion (s ≫ (AffineSpace PUnit D ↘ D)) := by rw [hs]; infer_instance
  have h2 : IsClosedImmersion s := IsClosedImmersion.of_comp s (AffineSpace PUnit D ↘ D)
  have h3 : (s.ker.support : Set (AffineSpace PUnit D)) = Set.range s := by
    rw [Scheme.Hom.support_ker]
    exact s.isClosedEmbedding.isClosed_range.closure_eq
  have h4 : s.ker = ofIdealTop (Ideal.span {AffineSpace.coord D PUnit.unit}) :=
    ker_zeroSection_eq_ofIdealTop D
  change x ∈ Set.range s ↔ _
  rw [← h3, h4]
  refine (Stacks.Divisors.mem_support_ofIdealTop_span_singleton_iff _ x).trans (not_congr ?_)
  exact (Scheme.mem_basicOpen_top _ _ x).symm

/-- A point of a trivialized line bundle lies on the zero section exactly when the fibre coordinate
is not a unit there. -/
theorem mem_range_section_iff_of_chart {L X : Scheme.{u}} (p : L ⟶ X) (s : X ⟶ L)
    (hsp : s ≫ p = 𝟙 X) (D : X.Opens)
    (e : (p ⁻¹ᵁ D).toScheme ≅ AffineSpace PUnit.{u + 1} D.toScheme)
    (sD : D.toScheme ⟶ (p ⁻¹ᵁ D).toScheme) (h1 : sD ≫ (p ⁻¹ᵁ D).ι = D.ι ≫ s)
    (h2 : sD ≫ e.hom = AffineSpace.homOfVector (𝟙 D.toScheme) (fun _ => 0))
    (q : L) (hq : q ∈ p ⁻¹ᵁ D) :
    q ∈ Set.range s ↔ (⟨q, hq⟩ : (p ⁻¹ᵁ D).toScheme) ∉
      (p ⁻¹ᵁ D).toScheme.basicOpen
        (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)) := by
  let q' : (p ⁻¹ᵁ D).toScheme := ⟨q, hq⟩
  have hb : q' ∈ (p ⁻¹ᵁ D).toScheme.basicOpen
      (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)) ↔
      e.hom q' ∈ (AffineSpace PUnit D.toScheme).basicOpen
        (AffineSpace.coord D.toScheme PUnit.unit) := by
    have h := Scheme.preimage_basicOpen e.hom (AffineSpace.coord D.toScheme PUnit.unit)
    exact (Iff.of_eq (congrArg (fun U : (p ⁻¹ᵁ D).toScheme.Opens => q' ∈ U) h)).symm
  refine Iff.trans ?_ (not_congr hb).symm
  rw [← mem_range_zeroSection_iff, ← h2]
  have hv1 : ∀ d, (sD d).1 = s d.1 := fun d => congrArg (fun k : D.toScheme ⟶ L => k d) h1
  have hinj : Function.Injective e.hom := e.hom.homeomorph.injective
  constructor
  · rintro ⟨x, hx⟩
    have hpx : p q = x := by
      rw [← hx]; exact congrArg (fun k : X ⟶ X => k x) hsp
    have hxD : x ∈ D := hpx ▸ hq
    refine ⟨⟨x, hxD⟩, ?_⟩
    change e.hom (sD ⟨x, hxD⟩) = e.hom q'
    exact congrArg _ (Subtype.ext ((hv1 ⟨x, hxD⟩).trans hx))
  · rintro ⟨d, hd⟩
    have h : sD d = q' := hinj hd
    exact ⟨d.1, (hv1 d).symm.trans (congrArg Subtype.val h)⟩

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The pull-back of a function of weight one under an equivariant morphism has weight one. -/
theorem weight_one_pullback {P L : Over 𝐒} [ModObj 𝐆 P] [ModObj 𝐆 L] (i : P ⟶ L)
    [IsModHom 𝐆 i] (t : Γ(L.left, ⊤))
    (ht : (γ[𝐆, L]).left.appTop t = (fst 𝐆 L).left.appTop
        (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) * (snd 𝐆 L).left.appTop t) :
    (γ[𝐆, P]).left.appTop (i.left.appTop t) = (fst 𝐆 P).left.appTop
        (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
      (snd 𝐆 P).left.appTop (i.left.appTop t) := by
  have hc : ∀ {X Y Z : Over 𝐒} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z.left, ⊤)),
      (f ≫ g).left.appTop x = f.left.appTop (g.left.appTop x) := by
    intro X Y Z f g x
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have hi : γ[𝐆, P] ≫ i = (𝐆 ◁ i) ≫ γ[𝐆, L] := IsModHom.smul_hom
  have h1 : (𝐆 ◁ i) ≫ fst 𝐆 L = fst 𝐆 P := whiskerLeft_fst _ _
  have h2 : (𝐆 ◁ i) ≫ snd 𝐆 L = snd 𝐆 P ≫ i := whiskerLeft_snd _ _
  rw [← hc, hi, hc, ht, map_mul, ← hc, ← hc, h1, h2, hc]

/-- The part of the blow-up of `J + (t)` on which `J` generates the ideal is a line bundle over the
blow-up of `J`, and the torus acts with weight one on the fibre coordinate of each chart. -/
@[blueprint "zero_section_open_chart"]
theorem exists_zeroSectionOpen_chart {Y X₁ W : Scheme.{0}} (y : Y ⟶ 𝐒) (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f) (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w)
    (W0 : W.Opens) (p : W0.toScheme ⟶ X₁)
    (hp : p ≫ f = W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y))
    (hgen : (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ w) =
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W0.ι ≫ w))
    (hmax : ∀ W' : W.Opens, (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W'.ι ≫ w) =
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W'.ι ≫ w) → W' ≤ W0)
    (s0 : X₁ ⟶ W0.toScheme) (hs0 : s0 ≫ W0.ι ≫ w = AffineSpace.homOfVector f (fun _ => 0))
    (hs0p : s0 ≫ p = 𝟙 X₁)
    [ModObj 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))]
    (hpinv : (γ[𝐆, Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left ≫ p =
      (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫ p)
    (hcoord : (γ[𝐆, Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]).left.appTop
        ((W0.ι ≫ w).appTop (AffineSpace.coord Y PUnit.unit)) =
      (fst 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
          ((W0.ι ≫ w).appTop (AffineSpace.coord Y PUnit.unit)))
    (x : X₁) :
    ∃ (D : X₁.Opens) (e : (p ⁻¹ᵁ D).toScheme ≅ AffineSpace PUnit D.toScheme),
      IsAffineOpen D ∧ x ∈ D ∧
      e.hom ≫ (AffineSpace PUnit D.toScheme ↘ D.toScheme) = p ∣_ D ∧
      (∃ (actD : ModObj 𝐆 (Over.mk ((p ⁻¹ᵁ D).ι ≫
            (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)).hom)))
        (iD : Over.mk ((p ⁻¹ᵁ D).ι ≫ (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)).hom) ⟶
          Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)),
        iD.left = (p ⁻¹ᵁ D).ι ∧
        (letI := actD;
          γ[𝐆, Over.mk ((p ⁻¹ᵁ D).ι ≫ (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)).hom)] ≫ iD
            = (𝐆 ◁ iD) ≫ γ[𝐆, Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)]) ∧
        (letI := actD;
          (γ[𝐆, Over.mk ((p ⁻¹ᵁ D).ι ≫
              (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)).hom)]).left.appTop
              (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit))
            = (fst 𝐆 (Over.mk ((p ⁻¹ᵁ D).ι ≫
                (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)).hom))).left.appTop
                (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
              * (snd 𝐆 (Over.mk ((p ⁻¹ᵁ D).ι ≫
                (Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)).hom))).left.appTop
                (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)))) ∧
      ∀ (q : W0.toScheme) (hq : q ∈ p ⁻¹ᵁ D),
        q ∈ Set.range s0 ↔
          (⟨q, hq⟩ : (p ⁻¹ᵁ D).toScheme)
            ∉ (p ⁻¹ᵁ D).toScheme.basicOpen
              (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)) := by
  obtain ⟨V, g, D, hD, e, hDa, hxD, -, -, hinv, he, ht⟩ :=
    exists_lineBundleChart J f hf w hw W0 p hp hgen hmax x
  obtain ⟨sD, h1, h2, h3⟩ := exists_zeroSection_chart f w W0 p s0 hs0 hs0p D _ hinv e ht
  have h4 : sD ≫ e.hom ≫ (AffineSpace PUnit D.toScheme ↘ D.toScheme) = 𝟙 _ := by rw [he, h2]
  rw [h4] at h3
  refine ⟨D, e, hDa, hxD, he, ?_, mem_range_section_iff_of_chart p s0 hs0p D e sD h1 h3⟩
  generalize (D.ι ≫ f).appLE V.1 ⊤ hD g.1 = gD at hinv ht
  let LL : Over 𝐒 := Over.mk (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y)
  obtain ⟨actD, iD, hiD, hmod, hsm⟩ := modObjRestrict_invariantOpen 𝐆 LL (p ⁻¹ᵁ D)
    (le_of_eq (congrArg (fun k : (𝐆 ⊗ LL).left ⟶ X₁ => k ⁻¹ᵁ D) hpinv).symm)
  refine ⟨actD, iD, hiD, hsm, ?_⟩
  let P : Over 𝐒 := Over.mk ((p ⁻¹ᵁ D).ι ≫ LL.hom)
  let : ModObj 𝐆 P := actD
  have : IsModHom 𝐆 iD := hmod
  let q : P ⟶ Over.mk (D.ι ≫ f ≫ y) := Over.homMk (p ∣_ D) (by
    change (p ∣_ D) ≫ D.ι ≫ f ≫ y = (p ⁻¹ᵁ D).ι ≫ W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ≫ y
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, reassoc_of% hp])
  have hq : γ[𝐆, P] ≫ q = snd 𝐆 P ≫ q := by
    apply Over.OverMorphism.ext
    rw [← cancel_mono D.ι]
    have e1 : (γ[𝐆, P]).left ≫ iD.left = (𝐆 ◁ iD).left ≫ (γ[𝐆, LL]).left :=
      congrArg CommaMorphism.left hsm
    have e2 : (𝐆 ◁ iD).left ≫ (snd 𝐆 LL).left = (snd 𝐆 P).left ≫ iD.left :=
      congrArg CommaMorphism.left (whiskerLeft_snd 𝐆 iD)
    have e3 : q.left ≫ D.ι = iD.left ≫ p := by rw [hiD]; exact morphismRestrict_ι p D
    rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, e3, reassoc_of% e1, hpinv,
      reassoc_of% e2]
  have hsmooth := smooth_zeroSectionOpen_projection J f hf w hw W0 p hp hgen
  refine chart_scaling q hq gD _ (iD.left.appTop
    ((W0.ι ≫ w).appTop (AffineSpace.coord Y PUnit.unit))) (weight_one_pullback iD _ hcoord) ?_ ?_
  · refine Eq.trans ?_ ht
    rw [hiD]
    exact (congrArg (fun k => k.hom (AffineSpace.coord Y PUnit.unit))
      (Scheme.Hom.comp_appTop (p ⁻¹ᵁ D).ι (W0.ι ≫ w))).symm
  · have hq' : q.left = p ∣_ D := rfl
    rw [hq', ← comap_ofIdealTop_span]
    have : Flat (p ∣_ D) := inferInstance
    exact hinv.comap_of_flat (p ∣_ D)

end HodgeAtoms
