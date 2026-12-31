module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».normalized_blow_up.complement_nonempty
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.iso_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.resolution_principalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.toroidal_of_toric_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Centers
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.IsoLocus
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Monomial
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import StacksFrontier.AlgebraicGeometry.RestrictIso
import StacksFrontier.AlgebraicGeometry.Topologies.HTopology.AlmostBlowUpSquareIndependence
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic

/-!
# One side of the canonical toroidal lift

Let `Wt` be the normalized blow-up of a variety `W` along an ideal that is étale locally, near the
images of the points of `Wt`, the pullback of a torus invariant ideal of a toric variety. Then the
canonical principalization of the ideal on the functorial resolution of `W` maps toroidally to
`Wt`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- In the situation of `exists_toric_lift_chart`, a closed point `q` of the normalized blow-up near
which the preimage of the torus is the complement `U` of the inverse image of the support has a
neighbourhood over which the lift `h` of the principalization is the base change of a toric morphism
along an étale morphism, compatibly with `U`. -/
private theorem exists_lift_square {W Wt : Over 𝐒} [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] {J : W.left.IdealSheafData} (f : Wt ⟶ W)
    (hf : IsNormalizedBlowUp J f.left)
    (hWn : ∀ x : W.left, IsIntegrallyClosed (W.left.presheaf.stalk x)) (T : Triple ℂ) :
    letI : W.left.Over 𝐒 := ⟨W.hom⟩
    haveI : LocallyOfFiniteType (W.left ↘ 𝐒) := ‹LocallyOfFiniteType W.hom›
    haveI : QuasiCompact (W.left ↘ 𝐒) := ‹QuasiCompact W.hom›
    haveI : IsSeparated (W.left ↘ 𝐒) := ‹IsSeparated W.hom›
    ∀ (e : T.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq W.left).last)
      (_ : e.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq W.left).composite ≫ W.hom = T.X.hom)
      (_ : T.E = .empty _)
      (_ : T.I = (J.comap ((Hironaka.Resolution.BRFunctor ℂ).seq W.left).composite).comap e.hom)
      (h : (Hironaka.Sequence.BP T).last ⟶ Wt.left)
      (_ : h ≫ f.left = ((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
        ((Hironaka.Resolution.BRFunctor ℂ).seq W.left).composite)
      (U : Wt.left.Opens) (_ : ∀ x, x ∈ U ↔ f.left x ∉ J.support) (q : Wt.left) (Ω : Wt.left.Opens)
      (_ : q ∈ Ω) (P : Over 𝐒) (k : P ⟶ W) (_ : IsOpenImmersion k.left) (X : ToricVarietyOver 𝐒)
      (θ : P.left ⟶ X.X.left) (JX : X.X.left.IdealSheafData) (_ : Etale θ)
      (_ : θ ≫ X.X.hom = P.hom)
      (_ : JX.comap X.action.smul.left =
        JX.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left)
      (_ : ∀ x ∈ Set.range X.embedding.left, x ∉ JX.support) (_ : JX.comap θ = J.comap k.left)
      (_ : ∀ y ∈ Ω, ∃ z, k.left z = f.left y ∧
        (θ z ∈ Set.range X.embedding.left ↔ f.left y ∉ J.support)),
      ∃ (V : Wt.left.Opens) (_ : q ∈ V) (Y₁ Y₂ : ToricVarietyOver 𝐒) (τ : Y₁.X ⟶ Y₂.X)
        (η : (h ⁻¹ᵁ V).toScheme ⟶ Y₁.X.left) (κ : V.toScheme ⟶ Y₂.X.left),
        @IsToricMorphism Y₁.toComplex Y₂.toComplex τ ∧ IsPullback η (h ∣_ V) τ.left κ ∧
        Etale κ ∧ κ ≫ Y₂.X.hom = V.ι ≫ Wt.hom ∧
        (∀ x, x.1 ∈ U ↔ κ x ∈ Set.range Y₂.embedding.left) ∧
        ∀ y, y.1 ∈ h ⁻¹ᵁ U ↔ η y ∈ Set.range Y₁.embedding.left := by
  intro e he hE hI h hh U hU q Ω hq P k hk X θ JX hθ hθS hinv hT hJX hΩ
  let : W.left.Over 𝐒 := ⟨W.hom⟩
  have : LocallyOfFiniteType (W.left ↘ 𝐒) := ‹LocallyOfFiniteType W.hom›
  have : QuasiCompact (W.left ↘ 𝐒) := ‹QuasiCompact W.hom›
  have : IsSeparated (W.left ↘ 𝐒) := ‹IsSeparated W.hom›
  let V : W.left.Opens := k.left.opensRange
  let ηV : V.toScheme ⟶ X.X.left := k.left.isoOpensRange.inv ≫ θ
  have hki : k.left.isoOpensRange.inv ≫ k.left = V.ι := Scheme.Hom.isoOpensRange_inv_comp _
  have hηV : ηV ≫ X.X.hom = V.ι ≫ W.hom := by
    rw [Category.assoc, hθS, ← hki, Category.assoc, Over.w]
  have hJV : JX.comap ηV = J.comap V.ι := by
    rw [Scheme.IdealSheafData.comap_comp, hJX, ← Scheme.IdealSheafData.comap_comp, hki]
  obtain ⟨z₀, hz₀, -⟩ := hΩ q hq
  obtain ⟨Z₁, W₁, τ, -, ηW, ηZ, h1, h2, hτ, h3, h4, hsq, -, -, -, -, -, -, h5, h6⟩ :=
    exists_toric_lift_chart hf hWn T e he hE hI h hh V ⟨k.left z₀, z₀, rfl⟩ X ηV hηV hinv hT hJV
  -- the points of `V` over `Ω` are mapped to the torus exactly outside the support
  have key : ∀ y : (f.left ⁻¹ᵁ V).toScheme, y.1 ∈ Ω →
      (y.1 ∈ U ↔ ηW y ∈ Set.range W₁.embedding.left) := fun y hy => by
    obtain ⟨z, hz, hz'⟩ := hΩ y.1 hy
    have h7 : k.left.isoOpensRange.inv ((f.left ∣_ V) y) = z := by
      refine k.left.isOpenEmbedding.injective ?_
      have h8 : k.left (k.left.isoOpensRange.inv ((f.left ∣_ V) y)) = V.ι ((f.left ∣_ V) y) := by
        rw [← Scheme.Hom.comp_apply, hki]
      rw [h8, hz, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
      rfl
    rw [hU, h5, Scheme.Hom.comp_apply, h7, hz']
  have key' : ∀ (a : Wt.left) (y : (f.left ⁻¹ᵁ V).toScheme), y.1 = a → a ∈ Ω →
      (a ∈ U ↔ ηW y ∈ Set.range W₁.embedding.left) := by
    rintro _ y rfl
    exact key y
  let V' : Wt.left.Opens := f.left ⁻¹ᵁ V ⊓ Ω
  have hle : V' ≤ f.left ⁻¹ᵁ V := inf_le_left
  have hsq' := isPullback_morphismRestrict_homOfLE hle hsq.flip
  refine ⟨V', ⟨⟨z₀, hz₀⟩, hq⟩, Z₁, W₁, τ, _, _, hτ, hsq'.flip, ?_, ?_, fun x => ?_, fun y => ?_⟩
  · infer_instance
  · rw [Category.assoc, h3, ← Category.assoc, Scheme.homOfLE_ι]
    exact congrArg (V'.ι ≫ ·) (Over.w f)
  · exact key' x.1 _ (Scheme.homOfLE_apply hle x) x.2.2
  · let z := (Hironaka.Sequence.BP T).last.homOfLE (h.preimage_mono hle) y
    have hz : ((h ∣_ f.left ⁻¹ᵁ V) z).1 = h y.1 :=
      (morphismRestrict_base_coe h _ z).trans (congrArg h (Scheme.homOfLE_apply _ y))
    exact (key' (h y.1) _ hz y.2.2).trans ((h5 _).trans (h6 z).symm)

/-- Let `f : Wt ⟶ W` be the normalized blow-up of a normal variety `W` along the pullback of an
ideal `J`, and let `U` be the preimage of the complement of the support. Suppose that near the image
of every closed point of `Wt` the variety `W` has an étale morphism `θ` to a toric variety such that
the ideal is the pullback of a torus invariant ideal without zeros on the torus, and that the points
of `U` near the given point are those mapped to the torus. Then the functorial resolution of `W`
followed by the canonical principalization of the ideal is one side of a canonical toroidal lift
for `U`. Over every open subset of `W` with an étale morphism to a toric variety as above the lift
`h` and the morphism `f` are base changes of toric morphisms whose composite is proper and an
isomorphism over the torus. -/
theorem IsNormalizedBlowUp.exists_canonicalToroidalLiftSide {W Wt : Over 𝐒} [IsIntegral W.left]
    [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsIntegral Wt.left]
    [IsSeparated Wt.hom] [LocallyOfFiniteType Wt.hom] [QuasiCompact Wt.hom]
    (hWn : ∀ x : W.left, IsIntegrallyClosed (W.left.presheaf.stalk x)) {Q : Scheme}
    (s : W.left ⟶ Q) (J : Q.IdealSheafData) (f : Wt ⟶ W)
    (hf : IsNormalizedBlowUp (J.comap s) f.left) (U : Wt.left.Opens)
    (hU : ∀ x, x ∈ U ↔ f.left x ∉ (J.comap s).support)
    (H : ∀ q : Wt.left, IsClosed ({q} : Set Wt.left) →
      ∃ (Ω : Wt.left.Opens) (_ : q ∈ Ω) (P : Over 𝐒) (k : P ⟶ W) (_ : IsOpenImmersion k.left)
        (X : ToricVarietyOver 𝐒) (θ : P.left ⟶ X.X.left) (JX : X.X.left.IdealSheafData),
        Etale θ ∧ θ ≫ X.X.hom = P.hom ∧
        JX.comap X.action.smul.left =
          JX.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left ∧
        (∀ x ∈ Set.range X.embedding.left, x ∉ JX.support) ∧
        JX.comap θ = (J.comap s).comap k.left ∧
        ∀ y ∈ Ω, ∃ z, k.left z = f.left y ∧
          (θ z ∈ Set.range X.embedding.left ↔ f.left y ∉ (J.comap s).support)) :
    ∃ (Y Z : Over 𝐒) (_ : IsIntegral Z.left) (_ : IsSeparated Z.hom)
      (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom) (rho : Y ⟶ W) (r : Z ⟶ Y)
      (h : Z ⟶ Wt), IsCanonicalToroidalLiftSide
        (fun X => (Hironaka.Resolution.BRFunctor ℂ).seq X.obj.left) s J f.left U rho r h ∧
      ∀ (V : W.left.Opens) (_ : (V : Set W.left).Nonempty) (X : ToricVarietyOver 𝐒)
        (ηV : V.toScheme ⟶ X.X.left) (_ : Etale ηV) (_ : ηV ≫ X.X.hom = V.ι ≫ W.hom)
        (JX : X.X.left.IdealSheafData)
        (_ : JX.comap X.action.smul.left =
          JX.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left)
        (_ : ∀ x ∈ Set.range X.embedding.left, x ∉ JX.support)
        (_ : JX.comap ηV = (J.comap s).comap V.ι),
        ∃ (Z₁ W₁ : ToricVarietyOver 𝐒) (τ : Z₁.X ⟶ W₁.X) (σ : W₁.X ⟶ X.X)
          (ηVW : (f.left ⁻¹ᵁ V).toScheme ⟶ W₁.X.left)
          (ηVZ : (h.left ⁻¹ᵁ f.left ⁻¹ᵁ V).toScheme ⟶ Z₁.X.left), Etale ηVW ∧
          @IsToricMorphism Z₁.toComplex W₁.toComplex τ ∧
          IsPullback ηVZ (h.left ∣_ f.left ⁻¹ᵁ V) τ.left ηVW ∧
          @IsToricMorphism W₁.toComplex X.toComplex σ ∧
          IsPullback ηVW (f.left ∣_ V) σ.left ηV ∧ (JX.comap σ.left).IsInvertible ∧
          IsProper (τ ≫ σ).left ∧ (∀ O : X.X.left.Opens,
            (O : Set X.X.left) = Set.range X.embedding.left → IsIso ((τ ≫ σ).left ∣_ O)) ∧
          ∀ z, (τ ≫ σ).left z ∈ Set.range X.embedding.left ↔ z ∈ Set.range Z₁.embedding.left := by
  let : W.left.Over 𝐒 := ⟨W.hom⟩
  have : LocallyOfFiniteType (W.left ↘ 𝐒) := ‹LocallyOfFiniteType W.hom›
  have : QuasiCompact (W.left ↘ 𝐒) := ‹QuasiCompact W.hom›
  have : IsSeparated (W.left ↘ 𝐒) := ‹IsSeparated W.hom›
  obtain ⟨x₀, hx₀⟩ := hf.exists_notMem_support
  obtain ⟨T, hTX, hTh, hTI, hTE⟩ := exists_triple_functorialResolution hx₀
  have hE : IsEmpty T.E.ι := by
    rw [hTE]
    exact inferInstanceAs (IsEmpty PEmpty)
  have he : (eqToIso hTX).hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq W.left).composite ≫ W.hom =
      T.X.hom := hTh.symm
  obtain ⟨p1, p2, p3, p4⟩ := functorialResolution_properties (X := W.left)
  obtain ⟨q1, q2, q3, q4, R, hR, hRJ, q5⟩ :=
    resolution_principalization_properties hx₀ T (eqToIso hTX) he hE hTI
  obtain ⟨h, hh⟩ := hf.exists_lift_principalization hx₀ T (eqToIso hTX) he hE hTI
  have hsquare := fun q Ω hq P k hk X θ JX => exists_lift_square f hf hWn T (eqToIso hTX) he hTE hTI
    h hh U hU q Ω hq P k hk X θ JX
  have hWf := Over.w f
  -- the schemes of the lift
  let Y : Over 𝐒 := Over.mk (((Hironaka.Resolution.BRFunctor ℂ).seq W.left).composite ≫ W.hom)
  let Z : Over 𝐒 := Over.mk ((Hironaka.Sequence.BP T).composite ≫ (eqToIso hTX).hom ≫ Y.hom)
  have hYsep : IsSeparated Y.hom := inferInstanceAs (IsSeparated (_ ≫ W.hom))
  have hYft : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (_ ≫ W.hom))
  have hYqc : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact (_ ≫ W.hom))
  have hZsep : IsSeparated Z.hom := inferInstanceAs (IsSeparated (_ ≫ _ ≫ Y.hom))
  have hZft : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (_ ≫ _ ≫ Y.hom))
  have hZqc : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (_ ≫ _ ≫ Y.hom))
  have hZint : IsIntegral Z.left := q1
  let rho : Y ⟶ W := Over.homMk ((Hironaka.Resolution.BRFunctor ℂ).seq W.left).composite rfl
  let r : Z ⟶ Y := Over.homMk ((Hironaka.Sequence.BP T).composite ≫ (eqToIso hTX).hom)
    (Category.assoc _ _ _)
  have hrp : IsProper r.left := inferInstanceAs (IsProper (_ ≫ (eqToIso hTX).hom))
  have hrhop : IsProper rho.left := p2
  let hZ : Z ⟶ Wt := Over.homMk h (by
    rw [← hWf, ← Category.assoc, hh]
    simp only [Category.assoc]
    rfl)
  have hhf : hZ.left ≫ f.left = r.left ≫ rho.left := hh
  -- the lift is proper and an isomorphism over an open set
  have hprop : IsProper hZ.left := by
    have h1 : IsProper (hZ.left ≫ f.left) := by
      rw [hhf]
      infer_instance
    have h2 : IsSeparated f.left := by
      have h3 : IsSeparated (f.left ≫ W.hom) := hWf.symm ▸ inferInstance
      exact IsSeparated.of_comp f.left W.hom
    exact IsProper.of_comp hZ.left f.left
  have hfR : IsIso (f.left ∣_ R) := by
    have hn : TauCeti.AlgebraicGeometry.IsNormalScheme W.left := ⟨fun _ => inferInstance, hWn⟩
    exact hf.isIso_restrict R hRJ
  have hisoR : IsIso (hZ.left ∣_ f.left ⁻¹ᵁ R) :=
    Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_comp hZ.left f.left R (hh ▸ q5) hfR
  have hRne : ((f.left ⁻¹ᵁ R : Wt.left.Opens) : Set Wt.left).Nonempty := by
    obtain ⟨y, hy⟩ := (f.left ∣_ R).surjective ⟨_, hR⟩
    exact ⟨y.1, y.2⟩
  have hdense : Dense ((f.left ⁻¹ᵁ R : Wt.left.Opens) : Set Wt.left) :=
    (f.left ⁻¹ᵁ R).isOpen.dense hRne
  have hdense' : Dense ((hZ.left ⁻¹ᵁ f.left ⁻¹ᵁ R : Z.left.Opens) : Set Z.left) := by
    refine (hZ.left ⁻¹ᵁ f.left ⁻¹ᵁ R).isOpen.dense ?_
    obtain ⟨x, hx⟩ := hRne
    obtain ⟨y, hy⟩ := (hZ.left ∣_ f.left ⁻¹ᵁ R).surjective ⟨x, hx⟩
    exact ⟨y.1, y.2⟩
  have hmod : TauCeti.AlgebraicGeometry.IsModification hZ.left :=
    { exists_isIso_morphismRestrict := ⟨_, hdense, hdense', hisoR⟩ }
  have htor : IsToroidalMorphism (hZ.left ⁻¹ᵁ U) U hZ := by
    refine isToroidalMorphism_of_toric_charts _ _ hZ (f.left ⁻¹ᵁ R) hRne fun q hq => ?_
    obtain ⟨Ω, hqΩ, P, k, hk, X, θ, JX, a1, a2, a3, a4, a5, a6⟩ := H q hq
    exact hsquare q Ω hqΩ P k hk X θ JX a1 a2 a3 a4 a5 a6
  have hYsm : Smooth Y.hom := p3
  have hZsm : Smooth Z.hom := by
    have h1 := q3
    simp only [Category.assoc] at h1
    exact h1
  -- the object to which the functorial resolution is applied
  let A : AlgScheme ℂ := .mk ⊤ W.hom ⟨{ }, inferInstance⟩
  have hAi : IsIntegral A.left := ‹IsIntegral W.left›
  have hA : A.left.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral A.left
  refine ⟨Y, Z, hZint, hZsep, hZft, hZqc, rho, r, hZ,
    (isCanonicalToroidalLiftSide_iff _ _ _ _ _ _ _ _).mpr ⟨p1, hYsep, hYft, hYqc, ⟨A, hA⟩, T, rfl,
      rfl, hTX, hTI, rfl, (Category.id_comp _).symm, hTh, hE,
      ⟨Hironaka.Sequence.BP_center_smooth_hasSncWith T, Hironaka.Sequence.BP_isIdealOfSncDivisor T,
        Hironaka.Sequence.BP_isIso_restrict T⟩, ?_, ?_, q4, hhf, hrp, hmod, hYsm, hZsm, htor.1,
      htor, ?_, fun U hU => ?_⟩, fun V hV X ηV hη hηS JX hinv hT hJX => ?_⟩
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (Category.id_comp _).symm
  · intro hW
    have h1 : IsProper Y.hom := inferInstanceAs (IsProper (_ ≫ W.hom))
    exact ⟨h1, inferInstanceAs (IsProper (_ ≫ _ ≫ Y.hom))⟩
  · have h1 : LocallyOfFinitePresentation (W.left ↘ 𝐒) := inferInstance
    exact Stacks.RestrictIso.isIso_morphismRestrict_of_le _
      (((W.left ↘ 𝐒).smooth_ι_comp_iff_le_smoothLocus U).mp hU) p4
  · obtain ⟨Z₁, W₁, τ, σ, ηW, ηZ, k1, -, k2, -, -, k3, k4, k5, k6, k7, k8, k9, -, -⟩ :=
      exists_toric_lift_chart hf hWn T (eqToIso hTX) he hTE hTI h hh V hV X ηV hηS hinv hT hJX
    exact ⟨Z₁, W₁, τ, σ, ηW, ηZ, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩

end HodgeAtoms
