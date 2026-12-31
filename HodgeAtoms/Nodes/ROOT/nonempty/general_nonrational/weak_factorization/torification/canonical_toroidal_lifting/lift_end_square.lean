module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Hironaka.Scheme.IdealSheaf.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.complement_nonempty
import HodgeAtoms.Nodes.«def».normalized_blow_up.iso_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_ideal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.invariant_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_square
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Toric squares for the lifted morphism over the normalized blow-up of the good quotient
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The normalized blow-up of a normal integral scheme meets the preimage of every nonempty open
subset. -/
theorem IsNormalizedBlowUp.preimage_nonempty {X X' : Scheme} [IsIntegral X] [IsIntegral X']
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] {I : X.IdealSheafData} {f : X' ⟶ X}
    (hf : IsNormalizedBlowUp I f) (V : X.Opens) (hV : (V : Set X).Nonempty) :
    ((f ⁻¹ᵁ V : X'.Opens) : Set X').Nonempty := by
  let U : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  have h1 : IsIso (f ∣_ U) := hf.isIso_restrict U fun _ h => h
  obtain ⟨x, hx⟩ := hf.exists_notMem_support
  obtain ⟨y, hy, hyV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen ⟨f x, hx⟩ hV
  obtain ⟨z, hz⟩ := (f ∣_ U).surjective ⟨y, hy⟩
  refine ⟨z.1, ?_⟩
  have h2 : ((f ∣_ U) ≫ U.ι) z = ((f ⁻¹ᵁ U).ι ≫ f) z :=
    congrArg (fun g : (f ⁻¹ᵁ U).toScheme ⟶ X => g z) (morphismRestrict_ι f U)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz] at h2
  have h3 : U.ι ⟨y, hy⟩ ∈ V := hyV
  exact (congrArg (· ∈ V) h2).mp h3

/-- Let `rQ : Q' ⟶ Q` and `fe : P' ⟶ P` be the normalized blow-ups along `J` and its pullback, let
`h : Z ⟶ P'` have the toric charts of the canonical toroidal lift, and let `QV` be an open
subscheme of `Q` over which `r : P ⟶ Q` is an étale base change of a proper toric morphism that is
an isomorphism over the torus and `J` is the pullback of a torus invariant ideal. Then `h ≫ r' : Z
⟶ Q'` has the same property over the points of an open set `D` of `Q'` that lie over `QV`. -/
theorem IsNormalizedBlowUp.exists_lift_end_square {P Q Q' P' Z QV P₁ : Over 𝐒} [IsIntegral Q.left]
    [Stacks.AlgebraicGeometry.IsNormal Q.left] [IsIntegral P.left]
    [TauCeti.AlgebraicGeometry.IsNormalScheme P.left] [IsIntegral P'.left] [Nonempty QV.left]
    {J : Q.left.IdealSheafData} (r : P ⟶ Q) (rQ : Q' ⟶ Q) (hrQ : IsNormalizedBlowUp J rQ.left)
    (fe : P' ⟶ P) (hfe : IsNormalizedBlowUp (J.comap r.left) fe.left) (r' : P' ⟶ Q')
    (hr' : r' ≫ rQ = fe ≫ r) (h : Z ⟶ P')
    (H : ∀ (V : P.left.Opens) (_ : (V : Set P.left).Nonempty) (X : ToricVarietyOver 𝐒)
        (ηV : V.toScheme ⟶ X.X.left) (_ : Etale ηV) (_ : ηV ≫ X.X.hom = V.ι ≫ P.hom)
        (JX : X.X.left.IdealSheafData)
        (_ : JX.comap X.action.smul.left =
          JX.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left)
        (_ : ∀ x ∈ Set.range X.embedding.left, x ∉ JX.support)
        (_ : JX.comap ηV = (J.comap r.left).comap V.ι),
        ∃ (Z₁ W₁ : ToricVarietyOver 𝐒) (τ : Z₁.X ⟶ W₁.X) (σ : W₁.X ⟶ X.X)
          (ηVW : (fe.left ⁻¹ᵁ V).toScheme ⟶ W₁.X.left)
          (ηVZ : (h.left ⁻¹ᵁ fe.left ⁻¹ᵁ V).toScheme ⟶ Z₁.X.left), Etale ηVW ∧
          @IsToricMorphism Z₁.toComplex W₁.toComplex τ ∧
          IsPullback ηVZ (h.left ∣_ fe.left ⁻¹ᵁ V) τ.left ηVW ∧
          @IsToricMorphism W₁.toComplex X.toComplex σ ∧
          IsPullback ηVW (fe.left ∣_ V) σ.left ηV ∧ (JX.comap σ.left).IsInvertible ∧
          IsProper (τ ≫ σ).left ∧ (∀ O : X.X.left.Opens,
            (O : Set X.X.left) = Set.range X.embedding.left → IsIso ((τ ≫ σ).left ∣_ O)) ∧
          ∀ z, (τ ≫ σ).left z ∈ Set.range X.embedding.left ↔ z ∈ Set.range Z₁.embedding.left)
    (D : Q'.left.Opens) (j : QV ⟶ Q) [IsOpenImmersion j.left] (a : P₁ ⟶ QV) (k : P₁ ⟶ P)
    (Y₁ Y₂ : ToricVarietyOver 𝐒) (τ : Y₁.X ⟶ Y₂.X) (O : Y₂.X.left.Opens) (θ : P₁.left ⟶ Y₁.X.left)
    (κ : QV.left ⟶ Y₂.X.left) (J₂ : Y₂.X.left.IdealSheafData)
    (hk : IsPullback k.left a.left r.left j.left)
    (hτ : IsToricMorphism (X := Y₁.toComplex) (X' := Y₂.toComplex) τ)
    (hO : (O : Set Y₂.X.left) = Set.range Y₂.embedding.left) [IsIso (τ.left ∣_ O)]
    (hτO : ∀ y, y ∈ Set.range Y₁.embedding.left ↔ τ.left y ∈ O) [IsProper τ.left]
    (hθ : IsPullback θ a.left τ.left κ) [Etale κ] (hκ : κ ≫ Y₂.X.hom = QV.hom)
    (hinv : J₂.comap Y₂.action.smul.left =
      J₂.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin Y₂.rank))).X Y₂.X).left)
    (hT₂ : ∀ y ∈ Set.range Y₂.embedding.left, y ∉ J₂.support) (hJ₂ : J₂.comap κ = J.comap j.left)
    (hkne : (Set.range k.left).Nonempty) :
    ∃ (Z₂ NV : Over 𝐒) (b : Z₂ ⟶ NV) (kZ : Z₂ ⟶ Z) (kN : NV ⟶ Q') (_ : IsOpenImmersion kN.left)
      (Z₁ N₁ : ToricVarietyOver 𝐒) (m : Z₁.X ⟶ N₁.X) (O' : N₁.X.left.Opens) (θ' : Z₂.left ⟶
      Z₁.X.left) (κ' : NV.left ⟶ N₁.X.left),
      (∀ y ∈ D, rQ.left y ∈ Set.range j.left → y ∈ Set.range kN.left) ∧
      IsPullback kZ.left b.left (h ≫ r').left kN.left ∧
      IsToricMorphism (X := Z₁.toComplex) (X' := N₁.toComplex) m ∧
      (O' : Set N₁.X.left) = Set.range N₁.embedding.left ∧ IsIso (m.left ∣_ O') ∧
      (∀ y, y ∈ Set.range Z₁.embedding.left ↔ m.left y ∈ O') ∧ IsProper m.left ∧
      IsPullback θ' b.left m.left κ' ∧ Etale κ' ∧ κ' ≫ N₁.X.hom = NV.hom ∧
      ∀ z, kN.left z ∈ D ∧ ∃ w, j.left w = rQ.left (kN.left z) ∧ (κ' z ∈ O' ↔ κ w ∈ O) := by
  have i₁ : IsIntegral QV.left := isIntegral_of_isOpenImmersion j.left
  have i₂ : IsOpenImmersion k.left := MorphismProperty.of_isPullback hk.flip inferInstance
  obtain ⟨ηV, sV, hsV, hηV⟩ := exists_opensRange_squares hk hθ
  have hηe : Etale ηV := MorphismProperty.of_isPullback hηV.flip ‹Etale κ›
  have hV : (k.left.opensRange : Set P.left).Nonempty := hkne
  have hηS : ηV ≫ Y₁.X.hom = k.left.opensRange.ι ≫ P.hom := by
    rw [← Over.w τ, ← Category.assoc, hηV.w, Category.assoc, hκ, ← Over.w j, ← Category.assoc,
      ← hsV.w, Category.assoc, Over.w]
  have hJX : (J₂.comap τ.left).comap ηV = (J.comap r.left).comap k.left.opensRange.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hηV.w, Scheme.IdealSheafData.comap_comp, hJ₂,
      ← Scheme.IdealSheafData.comap_comp, ← hsV.w, Scheme.IdealSheafData.comap_comp]
  obtain ⟨Z₁, W₁, τZ, σ, ηVW, ηVZ, _, hτZ, sq₁, hσ, sq₂, hinv', _, hiso', hmem'⟩ :=
    H _ hV Y₁ ηV hηe hηS (J₂.comap τ.left)
      (ToricVarietyOver.comap_invariant_of_isToricMorphism Y₁ Y₂ τ hτ hinv)
      (fun y hy h => hT₂ _ (hO.le ((hτO y).mp hy)) ((mem_support_comap τ.left J₂ y).mp h)) hJX
  obtain ⟨NV, ZV, kN, kZ, aN, b, N₁, m, O', θ', κ', q1, q2, hm, hO', hmO, hm', hmp, q3, _, hκS,
    hpt⟩ := hrQ.exists_toric_square_over_target h.left (congrArg Over.Hom.left hr') j.left _
      (hfe.preimage_nonempty _ hV) hsV Y₁ Y₂ τ hτ O hO hτO hηV hinv hT₂ hJ₂ Z₁ W₁ τZ σ hτZ sq₁ hσ
      sq₂ hinv' hiso' hmem'
  have i₃ : IsOpenImmersion kN := MorphismProperty.of_isPullback q1.flip inferInstance
  obtain ⟨b', q4, q5⟩ := exists_restrict_squares q2 q3 (kN ⁻¹ᵁ D)
  have hNS : κ' ≫ N₁.X.hom = kN ≫ Q'.hom := by
    rw [hκS, hκ, ← Over.w j, ← Category.assoc, ← q1.w, Category.assoc, Over.w]
  refine ⟨Over.mk (((b ⁻¹ᵁ kN ⁻¹ᵁ D).ι ≫ kZ) ≫ Z.hom), Over.mk (((kN ⁻¹ᵁ D).ι ≫ kN) ≫ Q'.hom),
    Over.homMk b' ?_, Over.homMk ((b ⁻¹ᵁ kN ⁻¹ᵁ D).ι ≫ kZ) rfl, Over.homMk ((kN ⁻¹ᵁ D).ι ≫ kN) rfl,
    inferInstanceAs (IsOpenImmersion ((kN ⁻¹ᵁ D).ι ≫ kN)), Z₁, N₁, m, O',
    (b ⁻¹ᵁ kN ⁻¹ᵁ D).ι ≫ θ', (kN ⁻¹ᵁ D).ι ≫ κ', fun y hy hyj => ?_, q4, hm, hO', hmO, hm', hmp, q5,
    inferInstanceAs (Etale ((kN ⁻¹ᵁ D).ι ≫ κ')), ?_, fun z => ⟨z.2, aN z.1, ?_, hpt z.1⟩⟩
  · change b' ≫ ((kN ⁻¹ᵁ D).ι ≫ kN) ≫ Q'.hom = ((b ⁻¹ᵁ kN ⁻¹ᵁ D).ι ≫ kZ) ≫ Z.hom
    rw [← Category.assoc, ← q4.w, Category.assoc]
    exact congrArg (((b ⁻¹ᵁ kN ⁻¹ᵁ D).ι ≫ kZ) ≫ ·) (Over.w (h ≫ r'))
  · obtain ⟨w, hw⟩ := hyj
    obtain ⟨n, hn, -⟩ := Scheme.exists_preimage_of_isPullback q1 y w hw.symm
    exact ⟨⟨n, (congrArg (· ∈ D) hn).mpr hy⟩, hn⟩
  · change ((kN ⁻¹ᵁ D).ι ≫ κ') ≫ N₁.X.hom = ((kN ⁻¹ᵁ D).ι ≫ kN) ≫ Q'.hom
    rw [Category.assoc, hNS, Category.assoc]
  · exact (congrArg (fun g : NV ⟶ Q.left => g z.1) q1.w).symm

end HodgeAtoms
