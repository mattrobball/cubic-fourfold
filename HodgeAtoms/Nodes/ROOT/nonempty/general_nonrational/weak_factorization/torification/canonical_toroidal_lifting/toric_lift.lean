module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.iso_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.invariant_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.toric_normalized_blow_up
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.toric_principalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.eq_of_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.group_action_map_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_morphism_to_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_resolution
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36Assembly
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# The canonical principalization of an invariant ideal maps to its normalized blow-up torically
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj
  TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Composites of morphisms that are equivariant and compatible with orbit maps along group morphisms
have the same properties. -/
private theorem comp_equivariant {TZ TY TX Z Y X : Over 𝐒} {aZ : TZ ⟶ Z} {aY : TY ⟶ Y}
    {aX : TX ⟶ X} {mZ : TZ ⊗ Z ⟶ Z} {mY : TY ⊗ Y ⟶ Y} {mX : TX ⊗ X ⟶ X} {fZ : TZ ⟶ TY}
    {fY : TY ⟶ TX} {ρZ : Z ⟶ Y} {ρY : Y ⟶ X} (h₁ : aZ ≫ ρZ = fZ ≫ aY) (h₂ : aY ≫ ρY = fY ≫ aX)
    (h₃ : (fZ ⊗ₘ ρZ) ≫ mY = mZ ≫ ρZ) (h₄ : (fY ⊗ₘ ρY) ≫ mX = mY ≫ ρY) :
    aZ ≫ ρZ ≫ ρY = (fZ ≫ fY) ≫ aX ∧ ((fZ ≫ fY) ⊗ₘ (ρZ ≫ ρY)) ≫ mX = mZ ≫ ρZ ≫ ρY := by
  constructor
  · rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]
  · rw [← tensorHom_comp_tensorHom, Category.assoc, h₄, ← Category.assoc, h₃, Category.assoc]

/-- A lift of an equivariant morphism along a separated equivariant morphism that is an isomorphism
over the dense orbit is equivariant and compatible with the orbit maps. -/
private theorem lift_equivariant {TZ TW TX Z W X : Over 𝐒} (aZ : TZ ⟶ Z) (aW : TW ⟶ W)
    (aX : TX ⟶ X) (mZ : TZ ⊗ Z ⟶ Z) (mW : TW ⊗ W ⟶ W) (mX : TX ⊗ X ⟶ X) (fZ : TZ ⟶ TX)
    (fW : TW ⟶ TX) (f : TZ ⟶ TW) (hf : f ≫ fW = fZ) (ρ : Z ⟶ X) (hρe : aZ ≫ ρ = fZ ≫ aX)
    (hρa : (fZ ⊗ₘ ρ) ≫ mX = mZ ≫ ρ) (σ : W ⟶ X) (hσe : aW ≫ σ = fW ≫ aX)
    (hσa : (fW ⊗ₘ σ) ≫ mX = mW ≫ σ) [IsSeparated σ.left] [AlgebraicGeometry.IsReduced TZ.left]
    [AlgebraicGeometry.IsReduced (TZ ⊗ Z).left] (hopen : IsOpenMap mZ.left)
    (hd : Dense (Set.range aZ.left)) (R : X.left.Opens) (hR : (R : Set X.left) = Set.range aX.left)
    [IsIso (σ.left ∣_ R)] (h : Z ⟶ W) (hh : h ≫ σ = ρ) :
    aZ ≫ h = f ≫ aW ∧ (f ⊗ₘ h) ≫ mW = mZ ≫ h := by
  have hmem : ∀ t : TZ.left, ρ.left (aZ.left t) ∈ R := fun t => by
    change ρ.left (aZ.left t) ∈ (R : Set X.left)
    rw [hR]
    exact ⟨fZ.left t, congrArg (fun k : TZ ⟶ X => k.left t) hρe.symm⟩
  constructor
  · have hc : (aZ ≫ h) ≫ σ = (f ≫ aW) ≫ σ := by
      rw [Category.assoc, hh, hρe, Category.assoc, hσe, ← Category.assoc, hf]
    refine Over.OverMorphism.ext
      (eq_of_comp_eq_of_dense σ.left R _ _ (congrArg CommaMorphism.left hc) ?_)
    have h1 : (aZ ≫ h).left ≫ σ.left = aZ.left ≫ ρ.left := by
      rw [← hh]
      exact Category.assoc _ _ _
    rw [h1]
    have h2 : (aZ.left ≫ ρ.left) ⁻¹ᵁ R = ⊤ := by
      ext t
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      exact hmem t
    rw [h2]
    exact dense_univ
  · have hc : ((f ⊗ₘ h) ≫ mW) ≫ σ = (mZ ≫ h) ≫ σ := by
      rw [Category.assoc, ← hσa, ← Category.assoc, tensorHom_comp_tensorHom, hf, hh, hρa,
        Category.assoc, hh]
    refine Over.OverMorphism.ext
      (eq_of_comp_eq_of_dense σ.left R _ _ (congrArg CommaMorphism.left hc) ?_)
    have h1 : ((f ⊗ₘ h) ≫ mW).left ≫ σ.left = mZ.left ≫ ρ.left :=
      (congrArg CommaMorphism.left hc).trans (by rw [← hh]; exact Category.assoc _ _ _)
    rw [h1]
    have hd' : Dense ((ρ.left ⁻¹ᵁ R : Z.left.Opens) : Set Z.left) := by
      refine hd.mono ?_
      rintro _ ⟨t, rfl⟩
      exact hmem t
    exact hd'.preimage hopen

/-- Let `ρ : Z ⟶ X` and `σ : W ⟶ X` be equivariant morphisms of toric varieties, where `σ` is
separated, an isomorphism over the torus and an isomorphism on tori. Then every morphism
`h : Z ⟶ W` over `X` is toric. -/
theorem ToricVarietyOver.isToricMorphism_of_comp_eq (Z W X : ToricVarietyOver 𝐒) (ρ : Z.X ⟶ X.X)
    (gZ : splitTorusOver 𝐒 (ULift.{0} (Fin Z.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)))
    (hρe : Z.embedding ≫ ρ = (Grp.forget (Over 𝐒)).map gZ ≫ X.embedding)
    (hρa : ((Grp.forget (Over 𝐒)).map gZ ⊗ₘ ρ) ≫ X.action.smul = Z.action.smul ≫ ρ)
    (σ : W.X ⟶ X.X)
    (gW : splitTorusOver 𝐒 (ULift.{0} (Fin W.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)))
    [IsIso gW] (hσe : W.embedding ≫ σ = (Grp.forget (Over 𝐒)).map gW ≫ X.embedding)
    (hσa : ((Grp.forget (Over 𝐒)).map gW ⊗ₘ σ) ≫ X.action.smul = W.action.smul ≫ σ)
    [IsSeparated σ.left] (R : X.X.left.Opens)
    (hR : (R : Set X.X.left) = Set.range X.embedding.left) [IsIso (σ.left ∣_ R)] (h : Z.X ⟶ W.X)
    (hh : h ≫ σ = ρ) : IsToricMorphism (X := Z.toComplex) (X' := W.toComplex) h := by
  let g := gZ ≫ inv gW
  have hg : (Grp.forget (Over 𝐒)).map g ≫ (Grp.forget (Over 𝐒)).map gW =
      (Grp.forget (Over 𝐒)).map gZ := by
    rw [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let TZ := splitTorusOver 𝐒 (ULift.{0} (Fin Z.rank))
  have hTsm : Smooth TZ.X.hom := smooth_splitTorusOver Z.rank
  have hTr : AlgebraicGeometry.IsReduced TZ.X.left := TZ.X.hom.isReduced_of_smooth
  have hZi : AlgebraicGeometry.IsIntegral Z.X.left := Z.integral
  have hsnd : Smooth (snd TZ.X Z.X).left := by
    change Smooth (Limits.pullback.snd TZ.X.hom Z.X.hom)
    infer_instance
  have hred : AlgebraicGeometry.IsReduced (TZ.X ⊗ Z.X).left :=
    (snd TZ.X Z.X).left.isReduced_of_smooth
  have hact : Smooth Z.action.smul.left := by
    let : ModObj TZ.X (Over.mk Z.X.hom) := Z.action
    exact groupActionMap_smooth TZ.X Z.X.hom
  have key := lift_equivariant (TZ := TZ.X)
    (TW := (splitTorusOver 𝐒 (ULift.{0} (Fin W.rank))).X)
    (TX := (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X) Z.embedding W.embedding X.embedding
    Z.action.smul W.action.smul X.action.smul ((Grp.forget (Over 𝐒)).map gZ)
    ((Grp.forget (Over 𝐒)).map gW) ((Grp.forget (Over 𝐒)).map g) hg ρ hρe hρa σ hσe hσa
    Z.action.smul.left.isOpenMap Z.embedding_dense R hR h hh
  exact ToricVarietyOver.isToricMorphism_toComplex Z W h g key.1 key.2

/-- The statement of `ToricVarietyOver.exists_toric_lift` for a toric blow-up sequence with smooth
last scheme in place of the functorial resolution. -/
private theorem exists_toric_lift_of_sequence (X : ToricVarietyOver 𝐒) {J : X.X.left.IdealSheafData}
    (hJ : J.comap X.action.smul.left =
      J.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left)
    (hT : ∀ x ∈ Set.range X.embedding.left, x ∉ J.support) {Wt : Scheme} {f : Wt ⟶ X.X.left}
    (hf : IsNormalizedBlowUp J f) (T : Triple ℂ) (hE : IsEmpty T.E.ι) {B : Scheme}
    (s : B ⟶ X.X.left) (hsm : Smooth (s ≫ X.X.hom)) (Y : ToricVarietyOver 𝐒) (iY : Y.X.left ≅ B)
    (ρY : Y.X ⟶ X.X)
    (gY : splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)))
    (hY : ρY.left = iY.hom ≫ s) (hY1 : Y.embedding ≫ ρY = (Grp.forget (Over 𝐒)).map gY ≫ X.embedding)
    (hY2 : ((Grp.forget (Over 𝐒)).map gY ⊗ₘ ρY) ≫ X.action.smul = Y.action.smul ≫ ρY)
    (hY3 : ∀ y : Y.X.left,
      ρY.left y ∈ Set.range X.embedding.left ↔ y ∈ Set.range Y.embedding.left)
    (e : T.X.left ≅ B) (he : e.hom ≫ s ≫ X.X.hom = T.X.hom) (hI : T.I = (J.comap s).comap e.hom)
    (h : (Hironaka.Sequence.BP T).last ⟶ Wt)
    (hh : h ≫ f = ((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫ s) :
    ∃ (Z W : ToricVarietyOver 𝐒) (iZ : Z.X.left ≅ (Hironaka.Sequence.BP T).last)
      (iW : W.X.left ≅ Wt) (τ : Z.X ⟶ W.X) (σ : W.X ⟶ X.X),
      τ.left = iZ.hom ≫ h ≫ iW.inv ∧
      IsToricMorphism (X := Z.toComplex) (X' := W.toComplex) τ ∧
      σ.left = iW.hom ≫ f ∧ IsToricMorphism (X := W.toComplex) (X' := X.toComplex) σ ∧
      iW.hom ≫ f ≫ X.X.hom = W.X.hom ∧
      (∀ w, f (iW.hom w) ∈ Set.range X.embedding.left ↔ w ∈ Set.range W.embedding.left) ∧
      ∀ z, f (h (iZ.hom z)) ∈ Set.range X.embedding.left ↔ z ∈ Set.range Z.embedding.left := by
  have hlft : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
  have hXi : AlgebraicGeometry.IsIntegral X.X.left := X.integral
  have hsmY : Smooth Y.X.hom := by
    have h1 : Y.X.hom = iY.hom ≫ s ≫ X.X.hom := by
      rw [← Over.w ρY, hY, Category.assoc]
    rw [h1]
    infer_instance
  let eY : T.X.left ≅ Y.X.left := e ≪≫ iY.symm
  have heY : eY.hom ≫ ρY.left = e.hom ≫ s := by
    change (e.hom ≫ iY.inv) ≫ ρY.left = _
    rw [hY, Category.assoc, iY.inv_hom_id_assoc]
  have hIY : T.I.comap eY.inv = J.comap ρY.left := by
    have h1 : (eY.inv ≫ e.hom) ≫ s = ρY.left := by
      rw [Category.assoc, ← heY, eY.inv_hom_id_assoc]
    rw [hI, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg J.comap h1
  obtain ⟨Z, iZ, ρZ, gZ, -, hZ, hZ1, hZ2, hZ3⟩ := Y.exists_principalization hsmY T eY
    (by rw [← Over.w ρY, ← Category.assoc, heY, Category.assoc, he]) hE
    (by
      rw [hIY]
      exact comap_ideal_invariant hY2 hJ)
    (fun y hy hs => by
      rw [hIY, Scheme.IdealSheafData.support_comap] at hs
      exact hT _ ((hY3 y).2 hy) hs)
  obtain ⟨W, iW, σ, gW, _, hW, hW1, hW2, hW3⟩ := X.exists_normalizedBlowUp hJ hT hf
  have hfac : (iZ.hom ≫ h ≫ iW.inv) ≫ σ.left = (ρZ ≫ ρY).left := by
    rw [Over.comp_left, hW, hZ]
    simp only [Category.assoc, iW.inv_hom_id_assoc, hh, heY]
  let τ : Z.X ⟶ W.X := Over.homMk (iZ.hom ≫ h ≫ iW.inv) (by
    rw [← Over.w σ, ← Category.assoc, hfac]
    exact Over.w (ρZ ≫ ρY))
  have hτ : τ ≫ σ = ρZ ≫ ρY := Over.OverMorphism.ext hfac
  have hemb : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
  have hnor : TauCeti.AlgebraicGeometry.IsNormalScheme X.X.left := X.normal
  have hiso : IsIso (σ.left ∣_ X.embedding.left.opensRange) := by
    have h1 : IsIso (f ∣_ X.embedding.left.opensRange) :=
      hf.isIso_restrict X.embedding.left.opensRange fun x hx => hT x hx
    have h2 : IsIso (iW.hom ∣_ f ⁻¹ᵁ X.embedding.left.opensRange) := inferInstance
    rw [hW, morphismRestrict_comp]
    exact IsIso.comp_isIso' h2 h1
  have hprop : IsProper f := hf.isProper X.X.hom
  have hsep : IsSeparated σ.left := by
    rw [hW]
    infer_instance
  have hcomp := comp_equivariant (TZ := (splitTorusOver 𝐒 (ULift.{0} (Fin Z.rank))).X)
    (TY := (splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X)
    (TX := (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X) hZ1 hY1 hZ2 hY2
  refine ⟨Z, W, iZ, iW, τ, σ, rfl, ToricVarietyOver.isToricMorphism_of_comp_eq Z W X (ρZ ≫ ρY)
    (gZ ≫ gY) (by rw [Functor.map_comp]; exact hcomp.1) (by rw [Functor.map_comp]; exact hcomp.2) σ
    gW hW1 hW2 X.embedding.left.opensRange rfl τ hτ, hW,
    ToricVarietyOver.isToricMorphism_toComplex W X σ gW hW1 hW2, ?_, ?_, ?_⟩
  · rw [← Over.w σ, hW, Category.assoc]
  · intro w
    rw [← hW3 w, hW]
    rfl
  · intro z
    rw [← hZ3 z, ← hY3 (ρZ.left z)]
    have h1 : f (h (iZ.hom z)) = ρY.left (ρZ.left z) := by
      have h2 : iZ.hom ≫ h ≫ f = ρZ.left ≫ ρY.left := by
        rw [hh, hZ]
        simp only [Category.assoc, heY]
      exact congrArg (fun k : Z.X.left ⟶ X.X.left => k z) h2
    rw [h1]

/-- Let `X` be a complex toric variety and `J` a torus-invariant ideal that is the unit ideal on the
torus. The canonical principalization of the pullback of `J` to the functorial resolution of `X` and
the normalized blow-up of `X` along `J` are toric varieties with the preimages of the torus as tori,
and the morphism from the second to `X` and every morphism over `X` from the first to the second are
toric. -/
theorem ToricVarietyOver.exists_toric_lift (X : ToricVarietyOver 𝐒) {J : X.X.left.IdealSheafData}
    (hJ : J.comap X.action.smul.left =
      J.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left)
    (hT : ∀ x ∈ Set.range X.embedding.left, x ∉ J.support) {Wt : Scheme} {f : Wt ⟶ X.X.left}
    (hf : IsNormalizedBlowUp J f) (T : Triple ℂ) (hE : IsEmpty T.E.ι) :
    letI : X.X.left.Over 𝐒 := ⟨X.X.hom⟩
    have : LocallyOfFiniteType (X.X.left ↘ 𝐒) := X.locallyOfFiniteType
    have : QuasiCompact (X.X.left ↘ 𝐒) := X.quasiCompact
    have : IsSeparated (X.X.left ↘ 𝐒) := X.separated
    ∀ (e : T.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).last)
      (_ : e.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).composite ≫ X.X.hom = T.X.hom)
      (_ : T.I = (J.comap ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).composite).comap e.hom)
      (h : (Hironaka.Sequence.BP T).last ⟶ Wt)
      (_ : h ≫ f = ((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
        ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).composite),
      ∃ (Z W : ToricVarietyOver 𝐒) (iZ : Z.X.left ≅ (Hironaka.Sequence.BP T).last)
        (iW : W.X.left ≅ Wt) (τ : Z.X ⟶ W.X) (σ : W.X ⟶ X.X),
        τ.left = iZ.hom ≫ h ≫ iW.inv ∧
        IsToricMorphism (X := Z.toComplex) (X' := W.toComplex) τ ∧
        σ.left = iW.hom ≫ f ∧ IsToricMorphism (X := W.toComplex) (X' := X.toComplex) σ ∧
        iW.hom ≫ f ≫ X.X.hom = W.X.hom ∧
        (∀ w, f (iW.hom w) ∈ Set.range X.embedding.left ↔ w ∈ Set.range W.embedding.left) ∧
        ∀ z, f (h (iZ.hom z)) ∈ Set.range X.embedding.left ↔ z ∈ Set.range Z.embedding.left := by
  let : X.X.left.Over 𝐒 := ⟨X.X.hom⟩
  have hft : LocallyOfFiniteType (X.X.left ↘ 𝐒) := X.locallyOfFiniteType
  have hqc : QuasiCompact (X.X.left ↘ 𝐒) := X.quasiCompact
  have hsep : IsSeparated (X.X.left ↘ 𝐒) := X.separated
  have hXi : AlgebraicGeometry.IsIntegral X.X.left := X.integral
  intro _ _ _ e he hI h hh
  have hXre : X.X.left.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral _
  obtain ⟨Y, iY, ρY, gY, -, hY, hY1, hY2, hY3⟩ := X.exists_functorialResolution
  exact exists_toric_lift_of_sequence X hJ hT hf T hE _
    (Hironaka.Resolution.BR_smooth_last_of_class X.X.left hXre) Y iY ρY gY hY hY1 hY2 hY3 e he hI h
    hh

end HodgeAtoms
