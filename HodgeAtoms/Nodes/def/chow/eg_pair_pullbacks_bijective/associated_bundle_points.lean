module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_good_pair
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.torsorObject
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.hom
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_object
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.associated_bundle
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.pullback_free_coords
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

private lemma associatedBundle_hQC_pi
    {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {c_a : ℕ} (a : EdidinGrahamGoodPair G c_a) :
    letI := a.action
    QuasiCompact a.openTorsor.π.left := by
  letI := a.action
  let S := Spec (CommRingCat.of K)
  haveI : IsSeparated a.quotient.hom := a.separated
  haveI : IsOpenImmersion a.openTorsor.eps.left := a.isOpen
  haveI : IsLocallyNoetherian S := inferInstance
  haveI : CompactSpace (AffineSpace (ULift.{u} (Fin a.dimension)) S) :=
    QuasiCompact.compactSpace_of_compactSpace
      (f := (AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S)
  haveI : IsLocallyNoetherian (AffineSpace (ULift.{u} (Fin a.dimension)) S) :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S)
  haveI : IsNoetherian (AffineSpace (ULift.{u} (Fin a.dimension)) S) := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace (AffineSpace (ULift.{u} (Fin a.dimension)) S) :=
    AlgebraicGeometry.IsNoetherian.noetherianSpace
  haveI : TopologicalSpace.NoetherianSpace
      (Over.mk ((AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S)).left :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (AffineSpace (ULift.{u} (Fin a.dimension)) S))
  have hNoethE : TopologicalSpace.NoetherianSpace a.openTorsor.E.left :=
    a.openTorsor.eps.left.isOpenEmbedding.isInducing.noetherianSpace
  haveI : CompactSpace a.openTorsor.E.left := hNoethE.compactSpace
  haveI : QuasiCompact a.openTorsor.E.hom := inferInstance
  haveI : QuasiCompact (a.openTorsor.π.left ≫ a.quotient.hom) := by
    rw [a.openTorsor.π.w]; infer_instance
  exact QuasiCompact.of_comp a.openTorsor.π.left a.quotient.hom

private lemma associatedBundle_hisIso_torsor
    {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {B : Over (Spec (CommRingCat.of K))}
    (x y : QuotientStackObj G (Over.mk (𝟙 (Spec (CommRingCat.of K)))) B)
    [QuasiCompact x.π.left] (u : x.E ⟶ y.E)
    (hu_over : u ≫ y.π = x.π)
    (hu_mod : letI : ModObj G x.E := x.act; letI : ModObj G y.E := y.act; IsModHom G u) :
    IsIso u := by
  letI : ModObj G x.E := x.act
  letI : ModObj G y.E := y.act
  letI : IsFppfGTorsor x.π := x.isTorsor
  letI : IsFppfGTorsor y.π := y.isTorsor
  letI : IsModHom G u := hu_mod
  have hu_over_left : u.left ≫ y.π.left = x.π.left := congrArg CommaMorphism.left hu_over
  let pY := Limits.pullback.fst y.π.left x.π.left
  let pX := Limits.pullback.snd y.π.left x.π.left
  haveI : Surjective pY := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : Flat pY := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : QuasiCompact pY := MorphismProperty.pullback_fst _ _ inferInstance
  let τx : (G ⊗ x.E).left ≅ Limits.pullback x.π.left x.π.left :=
    asIso (fppfTorsorMap x.π IsFppfGTorsor.actOver)
  let τy : (G ⊗ y.E).left ≅ Limits.pullback y.π.left y.π.left :=
    asIso (fppfTorsorMap y.π IsFppfGTorsor.actOver)
  have hτx_fst : τx.hom ≫ Limits.pullback.fst _ _ = γ[G, x.E].left := by
    simp [τx, fppfTorsorMap]
  have hτx_snd : τx.hom ≫ Limits.pullback.snd _ _ = (snd G x.E).left := by
    simp [τx, fppfTorsorMap]
  have hτy_fst : τy.hom ≫ Limits.pullback.fst _ _ = γ[G, y.E].left := by
    simp [τy, fppfTorsorMap]
  have hτy_snd : τy.hom ≫ Limits.pullback.snd _ _ = (snd G y.E).left := by
    simp [τy, fppfTorsorMap]
  have hsrc_inv_cond :
      Limits.pullback.snd pY u.left ≫ x.π.left =
        (Limits.pullback.fst pY u.left ≫ pX) ≫ x.π.left := by
    calc Limits.pullback.snd pY u.left ≫ x.π.left
        = Limits.pullback.snd pY u.left ≫ u.left ≫ y.π.left :=
          congrArg (Limits.pullback.snd pY u.left ≫ ·) hu_over_left.symm
      _ = (Limits.pullback.snd pY u.left ≫ u.left) ≫ y.π.left := (Category.assoc _ _ _).symm
      _ = (Limits.pullback.fst pY u.left ≫ pY) ≫ y.π.left := by rw [← Limits.pullback.condition]
      _ = Limits.pullback.fst pY u.left ≫ pY ≫ y.π.left := Category.assoc _ _ _
      _ = Limits.pullback.fst pY u.left ≫ pX ≫ x.π.left := by rw [Limits.pullback.condition]
      _ = (Limits.pullback.fst pY u.left ≫ pX) ≫ x.π.left := (Category.assoc _ _ _).symm
  let homSrc : (G ⊗ x.E).left ⟶ Limits.pullback pY u.left :=
    Limits.pullback.lift
      (Limits.pullback.lift (γ[G, x.E].left ≫ u.left) (snd G x.E).left
        (by
          rw [Category.assoc, hu_over_left]
          exact congrArg CommaMorphism.left IsFppfGTorsor.actOver))
      γ[G, x.E].left (by simp [pY])
  let eSrc : (G ⊗ x.E).left ≅ Limits.pullback pY u.left :=
    { hom := homSrc
      inv := Limits.pullback.lift
        (Limits.pullback.snd pY u.left)
        (Limits.pullback.fst pY u.left ≫ pX)
        hsrc_inv_cond ≫ τx.inv
      hom_inv_id := by
        rw [← Category.assoc]
        have h1 : homSrc ≫
            Limits.pullback.lift (Limits.pullback.snd pY u.left)
              (Limits.pullback.fst pY u.left ≫ pX) hsrc_inv_cond = τx.hom := by
          apply Limits.pullback.hom_ext
          · simp [homSrc, hτx_fst]
          · simp [homSrc, pX, hτx_snd]
        exact (congrArg (· ≫ τx.inv) h1).trans τx.hom_inv_id
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · apply Limits.pullback.hom_ext
          · simp only [homSrc, Category.assoc, Limits.pullback.lift_fst, Category.id_comp, pY]
            rw [← Category.assoc τx.inv, ← hτx_fst, τx.inv_hom_id_assoc,
              Limits.pullback.lift_fst_assoc, ← Limits.pullback.condition]
          · simp only [homSrc, Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
              Category.id_comp, pX]
            rw [← hτx_snd, τx.inv_hom_id_assoc, Limits.pullback.lift_snd]
        · simp only [homSrc, Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
          rw [← hτx_fst, τx.inv_hom_id_assoc, Limits.pullback.lift_fst] }
  have htgt_cond : pY ≫ y.π.left = (pX ≫ u.left) ≫ y.π.left := by
    rw [Category.assoc, hu_over_left]; exact Limits.pullback.condition
  let g_tgt_left : Limits.pullback y.π.left x.π.left ⟶ G.left :=
    Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫ τy.inv ≫ (fst G y.E).left
  have hg_tgt_w : g_tgt_left ≫ G.hom = (Over.mk (pX ≫ x.E.hom)).hom := by
    have h1 : (fst G y.E).left ≫ G.hom = (snd G y.E).left ≫ y.E.hom :=
      (fst G y.E).w.trans (snd G y.E).w.symm
    calc g_tgt_left ≫ G.hom
        = Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫
            τy.inv ≫ ((fst G y.E).left ≫ G.hom) := by simp only [g_tgt_left, Category.assoc]
      _ = Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫
            τy.inv ≫ ((snd G y.E).left ≫ y.E.hom) := by rw [h1]
      _ = Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫
            τy.inv ≫ τy.hom ≫ Limits.pullback.snd y.π.left y.π.left ≫ y.E.hom := by
          rw [← hτy_snd, Category.assoc]
      _ = (Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫
            Limits.pullback.snd y.π.left y.π.left) ≫ y.E.hom := by
          rw [τy.inv_hom_id_assoc, Category.assoc]
      _ = (pX ≫ u.left) ≫ y.E.hom := by rw [Limits.pullback.lift_snd]
      _ = pX ≫ (u.left ≫ y.E.hom) := Category.assoc _ _ _
      _ = pX ≫ x.E.hom := congrArg (pX ≫ ·) u.w
  let invTgtOver : Over.mk (pX ≫ x.E.hom) ⟶ G ⊗ x.E :=
    CartesianMonoidalCategory.lift
      (Over.homMk g_tgt_left hg_tgt_w)
      (Over.homMk pX rfl : Over.mk (pX ≫ x.E.hom) ⟶ x.E)
  let homTgt : (G ⊗ x.E).left ⟶ Limits.pullback y.π.left x.π.left :=
    Limits.pullback.lift (γ[G, x.E].left ≫ u.left) (snd G x.E).left
      (by
        rw [Category.assoc, hu_over_left]
        exact congrArg CommaMorphism.left IsFppfGTorsor.actOver)
  let eTgt : (G ⊗ x.E).left ≅ Limits.pullback y.π.left x.π.left :=
    { hom := homTgt
      inv := invTgtOver.left
      hom_inv_id := by
        have hOver : Over.homMk (homTgt ≫ invTgtOver.left)
            (by
              rw [Category.assoc, invTgtOver.w]
              change homTgt ≫ pX ≫ x.E.hom = (G ⊗ x.E).hom
              rw [← Category.assoc, Limits.pullback.lift_snd]
              exact (snd G x.E).w) = 𝟙 (G ⊗ x.E) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply Over.OverMorphism.ext
            simp only [Over.comp_left, Over.homMk_left, Category.id_comp, Category.assoc]
            have hlift_fst : invTgtOver.left ≫ (fst G x.E).left = g_tgt_left := by
              rw [← Over.comp_left, lift_fst]; rfl
            rw [hlift_fst]
            have h1 : homTgt ≫ Limits.pullback.lift pY (pX ≫ u.left) htgt_cond =
                (G ◁ u).left ≫ τy.hom := by
              apply Limits.pullback.hom_ext
              · simp only [homTgt, Category.assoc, Limits.pullback.lift_fst, hτy_fst, pY]
                exact congrArg CommaMorphism.left hu_mod.smul_hom
              · simp only [Category.assoc, Limits.pullback.lift_snd, hτy_snd]
                calc homTgt ≫ pX ≫ u.left
                    = (homTgt ≫ pX) ≫ u.left := (Category.assoc _ _ _).symm
                  _ = (snd G x.E).left ≫ u.left := by rw [Limits.pullback.lift_snd]
                  _ = ((G ◁ u) ≫ snd G y.E).left := congrArg CommaMorphism.left (whiskerLeft_snd G u).symm
                  _ = (G ◁ u).left ≫ (snd G y.E).left := rfl
            dsimp only [g_tgt_left]
            rw [← Category.assoc, h1, Category.assoc, τy.hom_inv_id_assoc]
            rw [← Over.comp_left, whiskerLeft_fst]
          · apply Over.OverMorphism.ext
            simp only [Over.comp_left, Over.homMk_left, Category.id_comp, Category.assoc]
            have hlift_snd : invTgtOver.left ≫ (snd G x.E).left = pX := by
              rw [← Over.comp_left, lift_snd]; rfl
            rw [hlift_snd]
            simp [homTgt, pX]
        exact congrArg CommaMorphism.left hOver
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · simp only [homTgt, Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
          have h1 : (invTgtOver ≫ (G ◁ u)).left =
              Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫ τy.inv := by
            have hOver : invTgtOver ≫ (G ◁ u) =
                Over.homMk (Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫ τy.inv) (by
                  calc (Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫ τy.inv) ≫ (G ⊗ y.E).hom
                      = Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫
                          τy.inv ≫ ((snd G y.E).left ≫ y.E.hom) := by
                        rw [← (snd G y.E).w, Category.assoc]
                    _ = Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫
                          τy.inv ≫ τy.hom ≫ Limits.pullback.snd y.π.left y.π.left ≫ y.E.hom := by
                        rw [← hτy_snd, Category.assoc]
                    _ = (Limits.pullback.lift pY (pX ≫ u.left) htgt_cond ≫
                          Limits.pullback.snd y.π.left y.π.left) ≫ y.E.hom := by
                        rw [τy.inv_hom_id_assoc, Category.assoc]
                    _ = (pX ≫ u.left) ≫ y.E.hom := by rw [Limits.pullback.lift_snd]
                    _ = pX ≫ x.E.hom := by rw [Category.assoc, u.w]) := by
              apply CartesianMonoidalCategory.hom_ext
              · apply Over.OverMorphism.ext; simp [invTgtOver, g_tgt_left, Category.assoc]
              · apply Over.OverMorphism.ext
                simp only [invTgtOver, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
                  Over.comp_left, Over.homMk_left]
                rw [← hτy_snd, τy.inv_hom_id_assoc, Limits.pullback.lift_snd]
            exact congrArg CommaMorphism.left hOver
          erw [← Over.comp_left, ← Over.comp_left, hu_mod.smul_hom,
            ← Category.assoc, Over.comp_left, h1, ← hτy_fst, Category.assoc,
            τy.inv_hom_id_assoc, Limits.pullback.lift_fst]
        · simp only [homTgt, Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
          rw [← Over.comp_left, lift_snd]; rfl }
  have htri : eSrc.hom ≫ Limits.pullback.fst pY u.left = eTgt.hom :=
    Limits.pullback.lift_fst _ _ _
  haveI : IsIso (Limits.pullback.fst pY u.left) := by
    have : Limits.pullback.fst pY u.left = (eSrc.symm ≪≫ eTgt).hom := by
      dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [← htri, Iso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  have hu_iso_left : IsIso u.left :=
    MorphismProperty.of_pullback_fst_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (f := pY) (g := u.left) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      (by exact inferInstance)
  haveI : IsIso u.left := hu_iso_left
  have hu_eq : u = (Over.isoMk (asIso u.left) u.w).hom := Over.OverMorphism.ext rfl
  rw [hu_eq]
  infer_instance

private lemma associatedBundle_closedZ
    {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {c_a c_b : ℕ}
    (a : EdidinGrahamGoodPair G c_a) (b : EdidinGrahamGoodPair G c_b)
    (ℱ : FiniteLocallyFreeSheaf a.quotient.left) :
    letI := a.action
    letI := a.openTorsor.act
    letI := b.action
    letI := b.openTorsor.act
    let S := Spec (CommRingCat.of K)
    let I := ULift.{u} (Fin b.dimension)
    let V_b : Over S := Over.mk ((AffineSpace I S) ↘ S)
    let E_Ba := (MorphismProperty.Over.forget _ _ a.quotient.left).obj
      ((totalSpaceScheme a.quotient.left).obj ℱ)
    ∀ (covE : Limits.pullback a.openTorsor.E.hom V_b.hom ⟶ E_Ba.left)
      (_hcovE_comm : covE ≫ E_Ba.hom =
        Limits.pullback.fst a.openTorsor.E.hom V_b.hom ≫ a.openTorsor.π.left)
      (_hsq : IsPullback covE (Limits.pullback.fst a.openTorsor.E.hom V_b.hom)
        E_Ba.hom a.openTorsor.π.left)
      (_hcov_equiv : ∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left}
        {f₁ f₂ : Y ⟶ a.openTorsor.E.left}
        (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q)
        (g : Over.mk (q ≫ a.quotient.hom) ⟶ G)
        (_hg : CartesianMonoidalCategory.lift g
          (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
            Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫
            γ[G, a.openTorsor.E] =
          (Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) :
            Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E))
        (w₁ : Over.mk (q ≫ a.quotient.hom) ⟶ V_b),
        let w₂ : Over.mk (q ≫ a.quotient.hom) ⟶ V_b :=
          CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b]
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₁ w₁.left
            (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁, w₁.w]; rfl) ≫ covE =
          Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₂ w₂.left
            (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂, w₂.w]; rfl) ≫ covE),
    ∃ Z_Ba : Set E_Ba.left,
      IsClosed Z_Ba ∧
      covE.base ⁻¹' Z_Ba =
        (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base ⁻¹'
          (Set.range b.openTorsor.eps.left)ᶜ := by
  classical
  letI := a.action
  letI := a.openTorsor.act
  letI := b.action
  letI := b.openTorsor.act
  intro S I V_b E_Ba covE hcovE_comm hsq hcov_equiv
  letI : IsFppfGTorsor a.openTorsor.π := a.openTorsor.isTorsor
  letI : IsOpenImmersion b.openTorsor.eps.left := b.isOpen
  let Z_b : Set V_b.left := (Set.range b.openTorsor.eps.left)ᶜ
  let Z_Ba : Set E_Ba.left :=
    covE.base '' ((Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base ⁻¹' Z_b)
  have hZ_preimage : covE.base ⁻¹' Z_Ba =
      (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base ⁻¹' Z_b := by
    apply Set.Subset.antisymm
    · intro z₁ hz₁
      rcases hz₁ with ⟨z₂, hz₂, hcov_eq⟩
      obtain ⟨z, hz₁', hz₂'⟩ := Scheme.Pullback.exists_preimage_pullback z₁ z₂ hcov_eq.symm
      let Y := Limits.pullback covE covE
      let f₁ : Y ⟶ a.openTorsor.E.left :=
        Limits.pullback.fst covE covE ≫ Limits.pullback.fst a.openTorsor.E.hom V_b.hom
      let f₂ : Y ⟶ a.openTorsor.E.left :=
        Limits.pullback.snd covE covE ≫ Limits.pullback.fst a.openTorsor.E.hom V_b.hom
      let q : Y ⟶ a.quotient.left := f₁ ≫ a.openTorsor.π.left
      have hf₂ : f₂ ≫ a.openTorsor.π.left = q := by
        dsimp only [f₁, f₂, q]
        rw [Category.assoc, Category.assoc, ← hcovE_comm, ← Category.assoc,
          ← Limits.pullback.condition, Category.assoc, hcovE_comm]
      let τIso : (G ⊗ a.openTorsor.E).left ≅
          Limits.pullback a.openTorsor.π.left a.openTorsor.π.left :=
        asIso (fppfTorsorMap a.openTorsor.π IsFppfGTorsor.actOver)
      have hτ_fst : τIso.hom ≫ Limits.pullback.fst _ _ = γ[G, a.openTorsor.E].left := by
        simp [τIso, fppfTorsorMap]
      have hτ_snd : τIso.hom ≫ Limits.pullback.snd _ _ = (snd G a.openTorsor.E).left := by
        simp [τIso, fppfTorsorMap]
      let g : Over.mk (q ≫ a.quotient.hom) ⟶ G :=
        Over.homMk
          (Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv ≫ (fst G a.openTorsor.E).left)
          (by
            have h1 : (fst G a.openTorsor.E).left ≫ G.hom =
                (snd G a.openTorsor.E).left ≫ a.openTorsor.E.hom :=
              (fst G a.openTorsor.E).w.trans (snd G a.openTorsor.E).w.symm
            calc (Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv ≫ (fst G a.openTorsor.E).left) ≫ G.hom
                = Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv ≫
                    ((fst G a.openTorsor.E).left ≫ G.hom) := by simp only [Category.assoc]
              _ = Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv ≫
                    ((snd G a.openTorsor.E).left ≫ a.openTorsor.E.hom) := by rw [h1]
              _ = Limits.pullback.lift f₂ f₁ hf₂ ≫
                    τIso.inv ≫ τIso.hom ≫ Limits.pullback.snd _ _ ≫ a.openTorsor.E.hom := by
                  rw [← hτ_snd, Category.assoc]
              _ = (Limits.pullback.lift f₂ f₁ hf₂ ≫ Limits.pullback.snd _ _) ≫ a.openTorsor.E.hom := by
                  rw [τIso.inv_hom_id_assoc, Category.assoc]
              _ = f₁ ≫ a.openTorsor.E.hom := by rw [Limits.pullback.lift_snd]
              _ = (f₁ ≫ a.openTorsor.π.left) ≫ a.quotient.hom := by
                  rw [← a.openTorsor.π.w, ← Category.assoc]
              _ = (Over.mk (q ≫ a.quotient.hom)).hom := rfl)
      have hg : CartesianMonoidalCategory.lift g
          (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc]; rfl) :
            Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫
            γ[G, a.openTorsor.E] =
          (Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) :
            Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) := by
        have hlift : (CartesianMonoidalCategory.lift g
            (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc]; rfl) :
              Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E)).left =
            Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv := by
          have hOver : CartesianMonoidalCategory.lift g
              (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc]; rfl) :
                Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) =
              Over.homMk (Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv) (by
                calc (Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv) ≫ (G ⊗ a.openTorsor.E).hom
                    = Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv ≫
                        ((snd G a.openTorsor.E).left ≫ a.openTorsor.E.hom) := by
                      rw [← (snd G a.openTorsor.E).w, Category.assoc]
                  _ = Limits.pullback.lift f₂ f₁ hf₂ ≫
                        τIso.inv ≫ τIso.hom ≫ Limits.pullback.snd _ _ ≫ a.openTorsor.E.hom := by
                      rw [← hτ_snd, Category.assoc]
                  _ = (Limits.pullback.lift f₂ f₁ hf₂ ≫ Limits.pullback.snd _ _) ≫
                        a.openTorsor.E.hom := by
                      rw [τIso.inv_hom_id_assoc, Category.assoc]
                  _ = f₁ ≫ a.openTorsor.E.hom := by rw [Limits.pullback.lift_snd]
                  _ = (Over.mk (q ≫ a.quotient.hom)).hom := by
                      rw [← a.openTorsor.π.w, ← Category.assoc]; rfl) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply Over.OverMorphism.ext; simp [g, Category.assoc]
            · apply Over.OverMorphism.ext
              simp only [lift_snd, Over.comp_left, Over.homMk_left]
              calc f₁ = Limits.pullback.lift f₂ f₁ hf₂ ≫ Limits.pullback.snd _ _ :=
                    (Limits.pullback.lift_snd f₂ f₁ hf₂).symm
                _ = Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv ≫ τIso.hom ≫ Limits.pullback.snd _ _ := by
                    rw [τIso.inv_hom_id_assoc]
                _ = (Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv) ≫ τIso.hom ≫ Limits.pullback.snd _ _ :=
                    (Category.assoc _ _ _).symm
                _ = (Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv) ≫ (snd G a.openTorsor.E).left := by
                    rw [hτ_snd]
          exact congrArg CommaMorphism.left hOver
        apply Over.OverMorphism.ext
        calc (CartesianMonoidalCategory.lift g _ ≫ γ[G, a.openTorsor.E]).left
            = (Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv) ≫ γ[G, a.openTorsor.E].left := by
              rw [Over.comp_left, hlift]
          _ = (Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv) ≫
                (τIso.hom ≫ Limits.pullback.fst _ _) := congrArg (_ ≫ ·) hτ_fst.symm
          _ = Limits.pullback.lift f₂ f₁ hf₂ ≫ τIso.inv ≫ τIso.hom ≫ Limits.pullback.fst _ _ :=
              Category.assoc _ _ _
          _ = Limits.pullback.lift f₂ f₁ hf₂ ≫ Limits.pullback.fst _ _ := by
              rw [τIso.inv_hom_id_assoc]
          _ = f₂ := Limits.pullback.lift_fst f₂ f₁ hf₂
      let w₁ : Over.mk (q ≫ a.quotient.hom) ⟶ V_b :=
        Over.homMk
          (Limits.pullback.fst covE covE ≫ Limits.pullback.snd a.openTorsor.E.hom V_b.hom)
          (by
            calc (Limits.pullback.fst covE covE ≫ Limits.pullback.snd a.openTorsor.E.hom V_b.hom) ≫
                  V_b.hom
                = Limits.pullback.fst covE covE ≫
                    (Limits.pullback.snd a.openTorsor.E.hom V_b.hom ≫ V_b.hom) := Category.assoc _ _ _
              _ = Limits.pullback.fst covE covE ≫
                    (Limits.pullback.fst a.openTorsor.E.hom V_b.hom ≫ a.openTorsor.E.hom) := by
                  rw [← Limits.pullback.condition]
              _ = f₁ ≫ a.openTorsor.E.hom := (Category.assoc _ _ _).symm
              _ = q ≫ a.quotient.hom := by rw [← a.openTorsor.π.w, ← Category.assoc])
      let w₂ : Over.mk (q ≫ a.quotient.hom) ⟶ V_b :=
        Over.homMk
          (Limits.pullback.snd covE covE ≫ Limits.pullback.snd a.openTorsor.E.hom V_b.hom)
          (by
            calc (Limits.pullback.snd covE covE ≫ Limits.pullback.snd a.openTorsor.E.hom V_b.hom) ≫
                  V_b.hom
                = Limits.pullback.snd covE covE ≫
                    (Limits.pullback.snd a.openTorsor.E.hom V_b.hom ≫ V_b.hom) := Category.assoc _ _ _
              _ = Limits.pullback.snd covE covE ≫
                    (Limits.pullback.fst a.openTorsor.E.hom V_b.hom ≫ a.openTorsor.E.hom) := by
                  rw [← Limits.pullback.condition]
              _ = f₂ ≫ a.openTorsor.E.hom := (Category.assoc _ _ _).symm
              _ = q ≫ a.quotient.hom := by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂])
      have hact_w : CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b] = w₂ := by
        have heq := hcov_equiv rfl hf₂ g hg w₁
        have hL : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₁ w₁.left
            (by rw [← a.openTorsor.π.w, ← Category.assoc, w₁.w]; rfl) =
            Limits.pullback.fst covE covE := by
          apply Limits.pullback.hom_ext <;> simp [f₁, w₁]
        have hR : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₂ w₂.left
            (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂, w₂.w]; rfl) =
            Limits.pullback.snd covE covE := by
          apply Limits.pullback.hom_ext <;> simp [f₂, w₂]
        have hlift_eq :
            Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom)
              f₂ (CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b]).left
              (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂,
                (CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b]).w]; rfl) =
            Limits.pullback.snd covE covE := by
          apply hsq.hom_ext
          · rw [← heq, hL, Limits.pullback.condition]
          · simp [f₂]
        apply Over.OverMorphism.ext
        have hsnd := congrArg (· ≫ Limits.pullback.snd a.openTorsor.E.hom V_b.hom) hlift_eq
        simpa [w₂] using hsnd
      intro hmem₁
      apply hz₂
      let pt : Over.mk ((Y.fromSpecResidueField z ≫ q) ≫ a.quotient.hom) ⟶
          Over.mk (q ≫ a.quotient.hom) :=
        Over.homMk (Y.fromSpecResidueField z) rfl
      have hrange : Set.range (pt ≫ w₁).left.base ⊆ Set.range b.openTorsor.eps.left := by
        rintro _ ⟨x, rfl⟩
        have hx : (Y.fromSpecResidueField z).base x = z :=
          Scheme.fromSpecResidueField_apply z x
        change ((Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base
          ((Limits.pullback.fst covE covE).base ((Y.fromSpecResidueField z).base x))) ∈ _
        rw [hx, hz₁']
        exact hmem₁
      let lift₁ : Over.mk ((Y.fromSpecResidueField z ≫ q) ≫ a.quotient.hom) ⟶ b.openTorsor.E :=
        Over.homMk (IsOpenImmersion.lift b.openTorsor.eps.left (pt ≫ w₁).left hrange)
          (by
            calc IsOpenImmersion.lift b.openTorsor.eps.left (pt ≫ w₁).left hrange ≫ b.openTorsor.E.hom
                = IsOpenImmersion.lift b.openTorsor.eps.left (pt ≫ w₁).left hrange ≫
                    (b.openTorsor.eps.left ≫ V_b.hom) :=
                  congrArg (_ ≫ ·) b.openTorsor.eps.w.symm
              _ = (IsOpenImmersion.lift b.openTorsor.eps.left (pt ≫ w₁).left hrange ≫
                    b.openTorsor.eps.left) ≫ V_b.hom := (Category.assoc _ _ _).symm
              _ = (pt ≫ w₁).left ≫ V_b.hom :=
                  congrArg (· ≫ V_b.hom) (IsOpenImmersion.lift_fac b.openTorsor.eps.left (pt ≫ w₁).left hrange)
              _ = (Over.mk ((Y.fromSpecResidueField z ≫ q) ≫ a.quotient.hom)).hom := (pt ≫ w₁).w)
      have hlift₁_eps : lift₁ ≫ b.openTorsor.eps = pt ≫ w₁ := by
        apply Over.OverMorphism.ext
        exact IsOpenImmersion.lift_fac b.openTorsor.eps.left (pt ≫ w₁).left hrange
      let lift₂ : Over.mk ((Y.fromSpecResidueField z ≫ q) ≫ a.quotient.hom) ⟶ b.openTorsor.E :=
        CartesianMonoidalCategory.lift (pt ≫ g) lift₁ ≫ γ[G, b.openTorsor.E]
      have hlift₂_eps : lift₂ ≫ b.openTorsor.eps = pt ≫ w₂ := by
        have hcomp : CartesianMonoidalCategory.lift (pt ≫ g) lift₁ ≫
            (G ◁ b.openTorsor.eps) = pt ≫ CartesianMonoidalCategory.lift g w₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (whiskerLeft_fst G b.openTorsor.eps)).trans
                ((lift_fst (pt ≫ g) lift₁).trans
                  ((congrArg (pt ≫ ·) (lift_fst g w₁).symm).trans (Category.assoc _ _ _).symm)))
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (whiskerLeft_snd G b.openTorsor.eps)).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ b.openTorsor.eps) (lift_snd (pt ≫ g) lift₁)).trans
                    (hlift₁_eps.trans
                      ((congrArg (pt ≫ ·) (lift_snd g w₁).symm).trans (Category.assoc _ _ _).symm)))))
        calc lift₂ ≫ b.openTorsor.eps
            = CartesianMonoidalCategory.lift (pt ≫ g) lift₁ ≫
                (γ[G, b.openTorsor.E] ≫ b.openTorsor.eps) := Category.assoc _ _ _
          _ = CartesianMonoidalCategory.lift (pt ≫ g) lift₁ ≫
                ((G ◁ b.openTorsor.eps) ≫ γ[G, V_b]) :=
              congrArg (_ ≫ ·) b.openTorsor.isEquivariant.smul_hom
          _ = (CartesianMonoidalCategory.lift (pt ≫ g) lift₁ ≫ (G ◁ b.openTorsor.eps)) ≫
                γ[G, V_b] := (Category.assoc _ _ _).symm
          _ = (pt ≫ CartesianMonoidalCategory.lift g w₁) ≫ γ[G, V_b] := by rw [hcomp]
          _ = pt ≫ (CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b]) := Category.assoc _ _ _
          _ = pt ≫ w₂ := by rw [hact_w]
      have hne : Nonempty (Spec (Y.residueField z)) := inferInstance
      let x₀ : Spec (Y.residueField z) := Classical.arbitrary _
      refine ⟨lift₂.left.base x₀, ?_⟩
      have hpt := congrArg (fun m : Over.mk ((Y.fromSpecResidueField z ≫ q) ≫ a.quotient.hom) ⟶ V_b =>
        m.left.base x₀) hlift₂_eps
      dsimp only [Over.comp_left, Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at hpt
      rw [hpt]
      change (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base
        ((Limits.pullback.snd covE covE).base ((Y.fromSpecResidueField z).base x₀)) = _
      rw [Scheme.fromSpecResidueField_apply z x₀, hz₂']
    · exact Set.subset_preimage_image _ _
  haveI : Flat covE := MorphismProperty.of_isPullback hsq.flip inferInstance
  haveI : Surjective covE := MorphismProperty.of_isPullback hsq.flip inferInstance
  haveI : LocallyOfFinitePresentation covE := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hZ_closed : IsClosed Z_Ba := by
    have hqmap : Topology.IsQuotientMap covE.base :=
      covE.isOpenMap.isQuotientMap covE.continuous covE.surjective
    rw [← hqmap.isClosed_preimage, hZ_preimage]
    exact (b.openTorsor.eps.left.isOpenEmbedding.isOpen_range.isClosed_compl).preimage
      (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).continuous
  exact ⟨Z_Ba, hZ_closed, hZ_preimage⟩

private lemma associatedBundle_pointsBijection
    {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {c_a c_b : ℕ}
    (a : EdidinGrahamGoodPair G c_a) (b : EdidinGrahamGoodPair G c_b)
    (ℱ : FiniteLocallyFreeSheaf a.quotient.left) :
    letI := a.action
    letI := a.openTorsor.act
    letI := b.action
    letI := b.openTorsor.act
    let S := Spec (CommRingCat.of K)
    let I := ULift.{u} (Fin b.dimension)
    let V_b : Over S := Over.mk ((AffineSpace I S) ↘ S)
    let E_Ba := (MorphismProperty.Over.forget _ _ a.quotient.left).obj
      ((totalSpaceScheme a.quotient.left).obj ℱ)
    ∀ (triv : (Scheme.Modules.pullback a.openTorsor.π.left).obj ℱ.obj ≅
        (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj)
      (covE : Limits.pullback a.openTorsor.E.hom V_b.hom ⟶ E_Ba.left)
      (_hcovE_comm : covE ≫ E_Ba.hom =
        Limits.pullback.fst a.openTorsor.E.hom V_b.hom ≫ a.openTorsor.π.left)
      (_hsq : IsPullback covE (Limits.pullback.fst a.openTorsor.E.hom V_b.hom)
        E_Ba.hom a.openTorsor.π.left)
      (_hcov_lift : ∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left}
        (f : Y ⟶ a.openTorsor.E.left) (hf : f ≫ a.openTorsor.π.left = q)
        (s : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pullback q).obj ℱ.obj),
        let c := FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I
          (s ≫ (Scheme.Modules.pullbackCongr hf).inv.app ℱ.obj ≫
            (Scheme.Modules.pullbackComp f a.openTorsor.π.left).inv.app ℱ.obj ≫
            (Scheme.Modules.pullback f).map triv.hom ≫
            (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom)
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f
            (AffineSpace.homOfVector (q ≫ a.quotient.hom) c)
            (by erw [AffineSpace.homOfVector_over]; rw [← a.openTorsor.π.w, ← Category.assoc, hf]) ≫ covE =
          ((totalSpaceHomEquiv ℱ (Over.mk q)).symm s).left)
      (_hcov_equiv : ∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left}
        {f₁ f₂ : Y ⟶ a.openTorsor.E.left}
        (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q)
        (g : Over.mk (q ≫ a.quotient.hom) ⟶ G)
        (_hg : CartesianMonoidalCategory.lift g
          (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
            Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫
            γ[G, a.openTorsor.E] =
          (Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) :
            Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E))
        (w₁ : Over.mk (q ≫ a.quotient.hom) ⟶ V_b),
        let w₂ : Over.mk (q ≫ a.quotient.hom) ⟶ V_b :=
          CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b]
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₁ w₁.left
            (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁, w₁.w]; rfl) ≫ covE =
          Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₂ w₂.left
            (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂, w₂.w]; rfl) ≫ covE)
      (Z_Ba : Set E_Ba.left)
      (_hZ_preimage : covE.base ⁻¹' Z_Ba =
        (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base ⁻¹'
          (Set.range b.openTorsor.eps.left)ᶜ)
      (T : Scheme.{u}) (q : T ⟶ a.quotient.left),
    let qOver : Over.mk (q ≫ a.quotient.hom) ⟶ a.quotient := Over.homMk q rfl
    let Data := Σ (t_b : Over.mk (q ≫ a.quotient.hom) ⟶ b.quotient),
      QuotientStackHom (QuotientStack.pullbackObj qOver a.torsorObject)
        (QuotientStack.pullbackObj t_b b.torsorObject)
    ∃ (toData : ∀ (σ : Over.mk q ⟶ E_Ba), Set.range σ.left.base ⊆ Z_Baᶜ → Data)
      (ofData : Data → { σ : Over.mk q ⟶ E_Ba // Set.range σ.left.base ⊆ Z_Baᶜ }),
      (∀ σ hσ, (ofData (toData σ hσ)).val = σ) ∧
      (∀ d, toData (ofData d).val (ofData d).property = d) ∧
      (∀ (d : Data),
        let φ := (d.2.u ≫ Limits.pullback.fst b.openTorsor.π d.1) ≫ b.openTorsor.eps
        Limits.pullback.lift
            (Limits.pullback.fst a.openTorsor.π qOver).left φ.left
            (by exact (Limits.pullback.fst a.openTorsor.π qOver).w.trans φ.w.symm) ≫
          covE =
        (Limits.pullback.snd a.openTorsor.π qOver).left ≫ (ofData d).val.left) := by
  classical
  letI := a.action
  letI := a.openTorsor.act
  letI := b.action
  letI := b.openTorsor.act
  intro S I V_b E_Ba triv covE hcovE_comm hsq hcov_lift hcov_equiv Z_Ba hZ_preimage T q qOver Data
  let Z_b : Set V_b.left := (Set.range b.openTorsor.eps.left)ᶜ
  letI : IsFppfGTorsor a.openTorsor.π := a.openTorsor.isTorsor
  letI : IsFppfGTorsor b.openTorsor.π := b.openTorsor.isTorsor
  letI : IsOpenImmersion b.openTorsor.eps.left := b.isOpen
  haveI : QuasiCompact a.openTorsor.π.left := associatedBundle_hQC_pi a
  let coords : ∀ {Y : Scheme.{u}} {qY : Y ⟶ a.quotient.left} (f : Y ⟶ a.openTorsor.E.left)
      (_hf : f ≫ a.openTorsor.π.left = qY),
      (𝟙_ Y.Modules ⟶ (Scheme.Modules.pullback qY).obj ℱ.obj) → (I → Γ(Y, ⊤)) :=
    fun {Y qY} f hf s =>
      FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I
        (s ≫ (Scheme.Modules.pullbackCongr hf).inv.app ℱ.obj ≫
          (Scheme.Modules.pullbackComp f a.openTorsor.π.left).inv.app ℱ.obj ≫
          (Scheme.Modules.pullback f).map triv.hom ≫
          (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom)
  let E_q : Over S := Limits.pullback a.openTorsor.π qOver
  let p₁ : E_q ⟶ a.openTorsor.E := Limits.pullback.fst a.openTorsor.π qOver
  let p₂ : E_q ⟶ Over.mk (q ≫ a.quotient.hom) := Limits.pullback.snd a.openTorsor.π qOver
  let x_a : QuotientStackObj G (Over.mk (𝟙 S)) (Over.mk (q ≫ a.quotient.hom)) :=
    QuotientStack.pullbackObj qOver a.torsorObject
  letI : ModObj G E_q := x_a.act
  letI : IsFppfGTorsor p₂ := x_a.isTorsor
  have hp_comm : p₁.left ≫ a.openTorsor.π.left = p₂.left ≫ q :=
    congrArg CommaMorphism.left (Limits.pullback.condition (f := a.openTorsor.π) (g := qOver))
  haveI : QuasiCompact p₂.left := by
    have hpb : IsPullback p₁.left p₂.left a.openTorsor.π.left q :=
      IsPullback.map (Over.forget S) (IsPullback.of_hasPullback a.openTorsor.π qOver)
    exact MorphismProperty.of_isPullback hpb inferInstance
  haveI : QuasiCompact x_a.π.left := inferInstanceAs (QuasiCompact p₂.left)
  haveI : EffectiveEpi p₂.left := inferInstance
  have hdiff_Eq : ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ E_q.left) (hf : f₁ ≫ p₂.left = f₂ ≫ p₂.left),
      ∃ g : Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ G,
        CartesianMonoidalCategory.lift g
          (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
            Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ γ[G, E_q] =
        (Over.homMk f₂ (by rw [← p₂.w, ← Category.assoc, hf]; rfl) :
          Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) := by
    intro W f₁ f₂ hf
    let τEq : (G ⊗ E_q).left ≅ Limits.pullback p₂.left p₂.left :=
      asIso (fppfTorsorMap p₂ IsFppfGTorsor.actOver)
    have hτ_fst : τEq.hom ≫ Limits.pullback.fst _ _ = γ[G, E_q].left := by
      simp [τEq, fppfTorsorMap]
    have hτ_snd : τEq.hom ≫ Limits.pullback.snd _ _ = (snd G E_q).left := by
      simp [τEq, fppfTorsorMap]
    let g : Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ G :=
      Over.homMk
        (Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv ≫ (fst G E_q).left)
        (by
          have h1 : (fst G E_q).left ≫ G.hom = (snd G E_q).left ≫ E_q.hom :=
            (fst G E_q).w.trans (snd G E_q).w.symm
          calc (Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv ≫ (fst G E_q).left) ≫ G.hom
              = Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv ≫ ((fst G E_q).left ≫ G.hom) := by
                simp only [Category.assoc]
            _ = Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv ≫ ((snd G E_q).left ≫ E_q.hom) := by
                rw [h1]
            _ = Limits.pullback.lift f₂ f₁ hf.symm ≫
                  τEq.inv ≫ τEq.hom ≫ Limits.pullback.snd _ _ ≫ E_q.hom := by
                rw [← hτ_snd, Category.assoc]
            _ = (Limits.pullback.lift f₂ f₁ hf.symm ≫ Limits.pullback.snd _ _) ≫ E_q.hom := by
                rw [τEq.inv_hom_id_assoc, Category.assoc]
            _ = f₁ ≫ E_q.hom := by rw [Limits.pullback.lift_snd]
            _ = (Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom))).hom := by
                rw [← p₂.w, ← Category.assoc]; rfl)
    refine ⟨g, ?_⟩
    have hlift : (CartesianMonoidalCategory.lift g
        (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
          Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q)).left =
        Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv := by
      have hOver : CartesianMonoidalCategory.lift g
          (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
            Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) =
          Over.homMk (Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv) (by
            calc (Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv) ≫ (G ⊗ E_q).hom
                = Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv ≫ ((snd G E_q).left ≫ E_q.hom) := by
                  rw [← (snd G E_q).w, Category.assoc]
              _ = Limits.pullback.lift f₂ f₁ hf.symm ≫
                    τEq.inv ≫ τEq.hom ≫ Limits.pullback.snd _ _ ≫ E_q.hom := by
                  rw [← hτ_snd, Category.assoc]
              _ = (Limits.pullback.lift f₂ f₁ hf.symm ≫ Limits.pullback.snd _ _) ≫ E_q.hom := by
                  rw [τEq.inv_hom_id_assoc, Category.assoc]
              _ = f₁ ≫ E_q.hom := by rw [Limits.pullback.lift_snd]
              _ = (Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom))).hom := by
                  rw [← p₂.w, ← Category.assoc]; rfl) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply Over.OverMorphism.ext; simp [g, Category.assoc]
        · apply Over.OverMorphism.ext
          simp only [lift_snd, Over.comp_left, Over.homMk_left]
          calc f₁ = Limits.pullback.lift f₂ f₁ hf.symm ≫ Limits.pullback.snd _ _ :=
                (Limits.pullback.lift_snd f₂ f₁ hf.symm).symm
            _ = Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv ≫ τEq.hom ≫ Limits.pullback.snd _ _ := by
                rw [τEq.inv_hom_id_assoc]
            _ = (Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv) ≫ τEq.hom ≫ Limits.pullback.snd _ _ :=
                (Category.assoc _ _ _).symm
            _ = (Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv) ≫ (snd G E_q).left := by
                rw [hτ_snd]
      exact congrArg CommaMorphism.left hOver
    apply Over.OverMorphism.ext
    calc (CartesianMonoidalCategory.lift g _ ≫ γ[G, E_q]).left
        = (Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv) ≫ γ[G, E_q].left := by
          rw [Over.comp_left, hlift]
      _ = (Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv) ≫
            (τEq.hom ≫ Limits.pullback.fst _ _) := congrArg (_ ≫ ·) hτ_fst.symm
      _ = Limits.pullback.lift f₂ f₁ hf.symm ≫ τEq.inv ≫ τEq.hom ≫ Limits.pullback.fst _ _ :=
          Category.assoc _ _ _
      _ = Limits.pullback.lift f₂ f₁ hf.symm ≫ Limits.pullback.fst _ _ := by
          rw [τEq.inv_hom_id_assoc]
      _ = f₂ := Limits.pullback.lift_fst f₂ f₁ hf.symm
  have hp₁_mod : IsModHom G p₁ :=
    ⟨Limits.pullback.lift_fst _ _ _⟩
  let toData_full : ∀ (σ : Over.mk q ⟶ E_Ba), Set.range σ.left.base ⊆ Z_Baᶜ →
      { d : Data //
        ((d.2.u ≫ Limits.pullback.fst b.openTorsor.π d.1) ≫ b.openTorsor.eps) =
          Over.homMk (AffineSpace.homOfVector E_q.hom (coords p₁.left hp_comm
            (totalSpaceHomEquiv ℱ (Over.mk (p₂.left ≫ q))
              (Over.homMk (p₂.left ≫ σ.left) (by rw [Category.assoc]; exact congrArg (p₂.left ≫ ·) σ.w)))))
            (AffineSpace.homOfVector_over _ _) ∧
        p₂.left ≫ d.1.left =
          (d.2.u ≫ Limits.pullback.fst b.openTorsor.π d.1).left ≫ b.openTorsor.π.left } :=
    fun σ hσ =>
      let σ_Eq : Over.mk (p₂.left ≫ q) ⟶ E_Ba :=
        Over.homMk (p₂.left ≫ σ.left) (by rw [Category.assoc]; exact congrArg (p₂.left ≫ ·) σ.w)
      let s_Eq : 𝟙_ E_q.left.Modules ⟶ (Scheme.Modules.pullback (p₂.left ≫ q)).obj ℱ.obj :=
        totalSpaceHomEquiv ℱ (Over.mk (p₂.left ≫ q)) σ_Eq
      let φ : E_q ⟶ V_b :=
        Over.homMk (AffineSpace.homOfVector E_q.hom (coords p₁.left hp_comm s_Eq))
          (AffineSpace.homOfVector_over _ _)
      have hφ_cov : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ.left
          (by rw [p₁.w, φ.w]) ≫ covE = p₂.left ≫ σ.left := by
        have h1 := hcov_lift p₁.left hp_comm s_Eq
        rw [Equiv.symm_apply_apply] at h1
        have hEq_hom : E_q.hom = (p₂.left ≫ q) ≫ a.quotient.hom := by
          rw [Category.assoc, ← p₂.w]; rfl
        have hφ_left : φ.left =
            AffineSpace.homOfVector ((p₂.left ≫ q) ≫ a.quotient.hom) (coords p₁.left hp_comm s_Eq) := by
          dsimp only [φ]
          exact congrArg (fun h => AffineSpace.homOfVector h (coords p₁.left hp_comm s_Eq)) hEq_hom
        dsimp only [σ_Eq, Over.homMk_left] at h1
        simpa only [hφ_left] using h1
      have hφ_range : Set.range φ.left.base ⊆ Set.range b.openTorsor.eps.left := by
        rintro _ ⟨x, rfl⟩
        by_contra hnot
        have hmem : (Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ.left
            (by rw [p₁.w, φ.w])).base x ∈
            (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base ⁻¹' Z_b := by
          change (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base _ ∉ _
          rw [← ContinuousMap.comp_apply, ← TopCat.hom_comp, ← Scheme.Hom.comp_base,
            Limits.pullback.lift_snd]
          exact hnot
        rw [← hZ_preimage] at hmem
        have hmem' : (p₂.left ≫ σ.left).base x ∈ Z_Ba := by
          rw [← hφ_cov]; exact hmem
        exact hσ ⟨p₂.left.base x, rfl⟩ hmem'
      let ψ : E_q ⟶ b.openTorsor.E :=
        Over.homMk (IsOpenImmersion.lift b.openTorsor.eps.left φ.left hφ_range)
          (by
            rw [← b.openTorsor.eps.w, ← Category.assoc,
              IsOpenImmersion.lift_fac b.openTorsor.eps.left φ.left hφ_range, φ.w])
      have hψ_eps : ψ ≫ b.openTorsor.eps = φ :=
        Over.OverMorphism.ext (IsOpenImmersion.lift_fac b.openTorsor.eps.left φ.left hφ_range)
      have hφ_mod : IsModHom G φ := by
        constructor
        let Y := (G ⊗ E_q).left
        let f₁ : Y ⟶ a.openTorsor.E.left := (snd G E_q).left ≫ p₁.left
        let f₂ : Y ⟶ a.openTorsor.E.left := γ[G, E_q].left ≫ p₁.left
        let qY : Y ⟶ a.quotient.left := (snd G E_q).left ≫ p₂.left ≫ q
        have hf₁ : f₁ ≫ a.openTorsor.π.left = qY := by
          dsimp only [f₁, qY]; rw [Category.assoc, hp_comm]
        have hf₂ : f₂ ≫ a.openTorsor.π.left = qY := by
          dsimp only [f₂, qY]
          have hact : γ[G, E_q].left ≫ p₂.left = (snd G E_q).left ≫ p₂.left :=
            congrArg CommaMorphism.left (IsFppfGTorsor.actOver (π := p₂))
          rw [Category.assoc, hp_comm, ← Category.assoc, hact, Category.assoc]
        have hqY_eq : qY ≫ a.quotient.hom = (G ⊗ E_q).hom := by
          dsimp only [qY]
          calc ((snd G E_q).left ≫ p₂.left ≫ q) ≫ a.quotient.hom
              = (snd G E_q).left ≫ p₂.left ≫ (q ≫ a.quotient.hom) := by simp only [Category.assoc]
            _ = (snd G E_q).left ≫ E_q.hom := by erw [p₂.w]
            _ = (G ⊗ E_q).hom := (snd G E_q).w
        let g : Over.mk (qY ≫ a.quotient.hom) ⟶ G :=
          Over.homMk (fst G E_q).left (by rw [(fst G E_q).w, ← hqY_eq]; rfl)
        have hg : CartesianMonoidalCategory.lift g
            (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
              Over.mk (qY ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫
              γ[G, a.openTorsor.E] =
            (Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) :
              Over.mk (qY ≫ a.quotient.hom) ⟶ a.openTorsor.E) := by
          apply Over.OverMorphism.ext
          have hOver : CartesianMonoidalCategory.lift g
              (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
                Over.mk (qY ≫ a.quotient.hom) ⟶ a.openTorsor.E) =
              (Over.homMk (𝟙 Y) (by erw [Category.id_comp]; exact hqY_eq.symm) :
                Over.mk (qY ≫ a.quotient.hom) ⟶ G ⊗ E_q) ≫ (G ◁ p₁) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply Over.OverMorphism.ext; simp [g]
            · apply Over.OverMorphism.ext; simp [f₁]
          have h1 : (CartesianMonoidalCategory.lift g
              (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
                Over.mk (qY ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫ γ[G, a.openTorsor.E]).left =
              ((Over.homMk (𝟙 Y) (by erw [Category.id_comp]; exact hqY_eq.symm) :
                Over.mk (qY ≫ a.quotient.hom) ⟶ G ⊗ E_q) ≫ (γ[G, E_q] ≫ p₁)).left := by
            congr 1
            calc _ = ((Over.homMk (𝟙 Y) (by erw [Category.id_comp]; exact hqY_eq.symm) :
                    Over.mk (qY ≫ a.quotient.hom) ⟶ G ⊗ E_q) ≫ (G ◁ p₁)) ≫ γ[G, a.openTorsor.E] :=
                  congrArg (· ≫ γ[G, a.openTorsor.E]) hOver
              _ = _ ≫ ((G ◁ p₁) ≫ γ[G, a.openTorsor.E]) := Category.assoc _ _ _
              _ = _ ≫ (γ[G, E_q] ≫ p₁) := congrArg (_ ≫ ·) hp₁_mod.smul_hom.symm
          simp only [Over.comp_left, Over.homMk_left] at h1
          erw [Category.id_comp] at h1
          exact h1
        let w₁ : Over.mk (qY ≫ a.quotient.hom) ⟶ V_b :=
          Over.homMk ((snd G E_q).left ≫ φ.left)
            (by
              calc ((snd G E_q).left ≫ φ.left) ≫ V_b.hom
                  = (snd G E_q).left ≫ φ.left ≫ V_b.hom := Category.assoc _ _ _
                _ = (snd G E_q).left ≫ E_q.hom := by rw [φ.w]
                _ = (G ⊗ E_q).hom := (snd G E_q).w
                _ = (Over.mk (qY ≫ a.quotient.hom)).hom := hqY_eq.symm)
        have hcov_eq := hcov_equiv hf₁ hf₂ g hg w₁
        have hL_lift : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₁ w₁.left
            (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁, w₁.w]; rfl) =
            (snd G E_q).left ≫ Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom)
              p₁.left φ.left (by rw [p₁.w, φ.w]) := by
          apply Limits.pullback.hom_ext <;> simp [f₁, w₁]
        have hL : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₁ w₁.left
            (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁, w₁.w]; rfl) ≫ covE =
            (snd G E_q).left ≫ p₂.left ≫ σ.left :=
          (congrArg (· ≫ covE) hL_lift).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hφ_cov))
        have hR_cond : f₂ ≫ a.openTorsor.E.hom = (γ[G, E_q].left ≫ φ.left) ≫ V_b.hom := by
          calc f₂ ≫ a.openTorsor.E.hom
              = qY ≫ a.quotient.hom := by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]
            _ = (G ⊗ E_q).hom := hqY_eq
            _ = γ[G, E_q].left ≫ E_q.hom := γ[G, E_q].w.symm
            _ = γ[G, E_q].left ≫ φ.left ≫ V_b.hom := congrArg (_ ≫ ·) φ.w.symm
            _ = (γ[G, E_q].left ≫ φ.left) ≫ V_b.hom := (Category.assoc _ _ _).symm
        have hR_lift : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₂
            (γ[G, E_q].left ≫ φ.left) hR_cond =
            γ[G, E_q].left ≫ Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom)
              p₁.left φ.left (by rw [p₁.w, φ.w]) := by
          apply Limits.pullback.hom_ext <;> simp [f₂]
        have hR : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₂
            (γ[G, E_q].left ≫ φ.left) hR_cond ≫ covE =
            γ[G, E_q].left ≫ p₂.left ≫ σ.left :=
          (congrArg (· ≫ covE) hR_lift).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hφ_cov))
        have hact_eq : γ[G, E_q].left ≫ p₂.left = (snd G E_q).left ≫ p₂.left :=
          congrArg CommaMorphism.left (IsFppfGTorsor.actOver (π := p₂))
        have hlift_eq :
            Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom)
              f₂ (CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b]).left
              (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂,
                (CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b]).w]; rfl) =
            Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom)
              f₂ (γ[G, E_q].left ≫ φ.left) hR_cond := by
          apply hsq.hom_ext
          · rw [← hcov_eq, hL, hR, ← Category.assoc, ← hact_eq, Category.assoc]
          · simp
        have hsnd := congrArg (· ≫ Limits.pullback.snd a.openTorsor.E.hom V_b.hom) hlift_eq
        simp only [Limits.pullback.lift_snd] at hsnd
        apply Over.OverMorphism.ext
        rw [Over.comp_left, Over.comp_left, ← hsnd]
        have hOver2 : CartesianMonoidalCategory.lift g w₁ =
            (Over.homMk (𝟙 Y) (by erw [Category.id_comp]; exact hqY_eq.symm) :
              Over.mk (qY ≫ a.quotient.hom) ⟶ G ⊗ E_q) ≫ (G ◁ φ) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply Over.OverMorphism.ext; simp [g]
          · apply Over.OverMorphism.ext; simp [w₁]
        have h1 : (CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b]).left =
            ((Over.homMk (𝟙 Y) (by erw [Category.id_comp]; exact hqY_eq.symm) :
              Over.mk (qY ≫ a.quotient.hom) ⟶ G ⊗ E_q) ≫ ((G ◁ φ) ≫ γ[G, V_b])).left :=
          congrArg CommaMorphism.left ((congrArg (· ≫ γ[G, V_b]) hOver2).trans (Category.assoc _ _ _))
        rw [h1]
        change 𝟙 Y ≫ (G ◁ φ).left ≫ γ[G, V_b].left = _
        rw [Category.id_comp]
        rfl
      have hψ_mod : IsModHom G ψ := by
        constructor
        haveI : Mono b.openTorsor.eps := by
          refine ⟨fun {Z} h₁ h₂ hh => ?_⟩
          apply Over.OverMorphism.ext
          exact (cancel_mono b.openTorsor.eps.left).mp (congrArg CommaMorphism.left hh)
        apply (cancel_mono b.openTorsor.eps).mp
        calc (γ[G, E_q] ≫ ψ) ≫ b.openTorsor.eps
            = γ[G, E_q] ≫ (ψ ≫ b.openTorsor.eps) := Category.assoc _ _ _
          _ = γ[G, E_q] ≫ φ := congrArg (γ[G, E_q] ≫ ·) hψ_eps
          _ = (G ◁ φ) ≫ γ[G, V_b] := hφ_mod.smul_hom
          _ = (G ◁ (ψ ≫ b.openTorsor.eps)) ≫ γ[G, V_b] := congrArg (fun m => (G ◁ m) ≫ γ[G, V_b]) hψ_eps.symm
          _ = ((G ◁ ψ) ≫ (G ◁ b.openTorsor.eps)) ≫ γ[G, V_b] := congrArg (· ≫ γ[G, V_b]) (whiskerLeft_comp G ψ b.openTorsor.eps)
          _ = (G ◁ ψ) ≫ ((G ◁ b.openTorsor.eps) ≫ γ[G, V_b]) := Category.assoc _ _ _
          _ = (G ◁ ψ) ≫ (γ[G, b.openTorsor.E] ≫ b.openTorsor.eps) := congrArg ((G ◁ ψ) ≫ ·) b.openTorsor.isEquivariant.smul_hom.symm
          _ = ((G ◁ ψ) ≫ γ[G, b.openTorsor.E]) ≫ b.openTorsor.eps := (Category.assoc _ _ _).symm
      let t_b_left : T ⟶ b.quotient.left :=
        EffectiveEpi.desc p₂.left (ψ.left ≫ b.openTorsor.π.left) (fun {W} f₁ f₂ hf => by
          obtain ⟨g, hg⟩ := hdiff_Eq f₁ f₂ hf
          have h1 := congrArg (fun m => (m ≫ ψ ≫ b.openTorsor.π).left) hg
          simp only [Category.assoc, Over.comp_left, Over.homMk_left] at h1
          rw [← h1]
          have h2 : γ[G, E_q] ≫ ψ ≫ b.openTorsor.π = (snd G E_q) ≫ ψ ≫ b.openTorsor.π := by
            calc γ[G, E_q] ≫ ψ ≫ b.openTorsor.π
                = (γ[G, E_q] ≫ ψ) ≫ b.openTorsor.π := (Category.assoc _ _ _).symm
              _ = ((G ◁ ψ) ≫ γ[G, b.openTorsor.E]) ≫ b.openTorsor.π :=
                  congrArg (· ≫ b.openTorsor.π) hψ_mod.smul_hom
              _ = (G ◁ ψ) ≫ (γ[G, b.openTorsor.E] ≫ b.openTorsor.π) := Category.assoc _ _ _
              _ = (G ◁ ψ) ≫ (snd G b.openTorsor.E ≫ b.openTorsor.π) :=
                  congrArg ((G ◁ ψ) ≫ ·) (IsFppfGTorsor.actOver (π := b.openTorsor.π))
              _ = ((G ◁ ψ) ≫ snd G b.openTorsor.E) ≫ b.openTorsor.π := (Category.assoc _ _ _).symm
              _ = (snd G E_q ≫ ψ) ≫ b.openTorsor.π :=
                  congrArg (· ≫ b.openTorsor.π) (whiskerLeft_snd G ψ)
              _ = snd G E_q ≫ ψ ≫ b.openTorsor.π := Category.assoc _ _ _
          have h3 := congrArg CommaMorphism.left
            (congrArg (CartesianMonoidalCategory.lift g
              (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
                Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ ·) h2)
          simpa only [Over.comp_left, Category.assoc, lift_snd_assoc, Over.homMk_left] using h3.symm)
      have ht_b_fac : p₂.left ≫ t_b_left = ψ.left ≫ b.openTorsor.π.left :=
        EffectiveEpi.fac p₂.left (ψ.left ≫ b.openTorsor.π.left) _
      let t_b : Over.mk (q ≫ a.quotient.hom) ⟶ b.quotient :=
        Over.homMk t_b_left (by
          apply (cancel_epi p₂.left).mp
          rw [← Category.assoc, ht_b_fac, Category.assoc, b.openTorsor.π.w, ψ.w, p₂.w])
      have hfac_over : p₂ ≫ t_b = ψ ≫ b.openTorsor.π := Over.OverMorphism.ext ht_b_fac
      let x_b := QuotientStack.pullbackObj t_b b.torsorObject
      letI : ModObj G x_b.E := x_b.act
      let u : x_a.E ⟶ x_b.E := Limits.pullback.lift ψ p₂ hfac_over.symm
      have hu_over : u ≫ x_b.π = x_a.π := Limits.pullback.lift_snd _ _ _
      have hu_mod : IsModHom G u := by
        constructor
        apply Limits.pullback.hom_ext
        · have hpb_fst : γ[G, x_b.E] ≫ Limits.pullback.fst b.openTorsor.π t_b =
              (G ◁ Limits.pullback.fst b.openTorsor.π t_b) ≫ γ[G, b.openTorsor.E] :=
            Limits.pullback.lift_fst _ _ _
          calc (γ[G, E_q] ≫ u) ≫ Limits.pullback.fst b.openTorsor.π t_b
              = γ[G, E_q] ≫ (u ≫ Limits.pullback.fst b.openTorsor.π t_b) := Category.assoc _ _ _
            _ = γ[G, E_q] ≫ ψ := congrArg (γ[G, E_q] ≫ ·) (Limits.pullback.lift_fst _ _ _)
            _ = (G ◁ ψ) ≫ γ[G, b.openTorsor.E] := hψ_mod.smul_hom
            _ = (G ◁ (u ≫ Limits.pullback.fst b.openTorsor.π t_b)) ≫ γ[G, b.openTorsor.E] :=
                congrArg (fun m => (G ◁ m) ≫ γ[G, b.openTorsor.E]) (Limits.pullback.lift_fst _ _ _).symm
            _ = ((G ◁ u) ≫ (G ◁ Limits.pullback.fst b.openTorsor.π t_b)) ≫ γ[G, b.openTorsor.E] :=
                congrArg (· ≫ γ[G, b.openTorsor.E]) (whiskerLeft_comp G u _)
            _ = (G ◁ u) ≫ ((G ◁ Limits.pullback.fst b.openTorsor.π t_b) ≫ γ[G, b.openTorsor.E]) :=
                Category.assoc _ _ _
            _ = (G ◁ u) ≫ (γ[G, x_b.E] ≫ Limits.pullback.fst b.openTorsor.π t_b) :=
                congrArg ((G ◁ u) ≫ ·) hpb_fst.symm
            _ = ((G ◁ u) ≫ γ[G, x_b.E]) ≫ Limits.pullback.fst b.openTorsor.π t_b :=
                (Category.assoc _ _ _).symm
        · have hpb_snd : γ[G, x_b.E] ≫ Limits.pullback.snd b.openTorsor.π t_b =
              (snd G x_b.E) ≫ Limits.pullback.snd b.openTorsor.π t_b :=
            IsFppfGTorsor.actOver (π := x_b.π)
          calc (γ[G, E_q] ≫ u) ≫ Limits.pullback.snd b.openTorsor.π t_b
              = γ[G, E_q] ≫ (u ≫ Limits.pullback.snd b.openTorsor.π t_b) := Category.assoc _ _ _
            _ = γ[G, E_q] ≫ p₂ := congrArg (γ[G, E_q] ≫ ·) (Limits.pullback.lift_snd _ _ _)
            _ = snd G E_q ≫ p₂ := IsFppfGTorsor.actOver (π := p₂)
            _ = snd G E_q ≫ (u ≫ Limits.pullback.snd b.openTorsor.π t_b) :=
                congrArg (snd G E_q ≫ ·) (Limits.pullback.lift_snd _ _ _).symm
            _ = (snd G E_q ≫ u) ≫ Limits.pullback.snd b.openTorsor.π t_b := (Category.assoc _ _ _).symm
            _ = ((G ◁ u) ≫ snd G x_b.E) ≫ Limits.pullback.snd b.openTorsor.π t_b :=
                congrArg (· ≫ _) (whiskerLeft_snd G u).symm
            _ = (G ◁ u) ≫ (snd G x_b.E ≫ Limits.pullback.snd b.openTorsor.π t_b) :=
                Category.assoc _ _ _
            _ = (G ◁ u) ≫ (γ[G, x_b.E] ≫ Limits.pullback.snd b.openTorsor.π t_b) :=
                congrArg ((G ◁ u) ≫ ·) hpb_snd.symm
            _ = ((G ◁ u) ≫ γ[G, x_b.E]) ≫ Limits.pullback.snd b.openTorsor.π t_b :=
                (Category.assoc _ _ _).symm
      have hu_iso : IsIso u := associatedBundle_hisIso_torsor x_a x_b u hu_over hu_mod
      have hu_fst : u ≫ Limits.pullback.fst b.openTorsor.π t_b = ψ :=
        Limits.pullback.lift_fst ψ p₂ _
      have hu_fst_eps : (u ≫ Limits.pullback.fst b.openTorsor.π t_b) ≫ b.openTorsor.eps = φ := by
        rw [hu_fst]; exact hψ_eps
      have ht_b_eq : p₂.left ≫ t_b.left =
          (u ≫ Limits.pullback.fst b.openTorsor.π t_b).left ≫ b.openTorsor.π.left := by
        rw [hu_fst]; exact ht_b_fac
      ⟨⟨t_b, ⟨u, hu_over, hu_iso, hu_mod, Over.mkIdTerminal.hom_ext _ _⟩⟩, hu_fst_eps, ht_b_eq⟩
  let toData : ∀ (σ : Over.mk q ⟶ E_Ba), Set.range σ.left.base ⊆ Z_Baᶜ → Data :=
    fun σ hσ => (toData_full σ hσ).val
  let ofData_full : ∀ d : Data,
      { σ : Over.mk q ⟶ E_Ba //
        Set.range σ.left.base ⊆ Z_Baᶜ ∧
        p₂.left ≫ σ.left =
          Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left
            ((d.2.u ≫ Limits.pullback.fst b.openTorsor.π d.1) ≫ b.openTorsor.eps).left
            (p₁.w.trans ((d.2.u ≫ Limits.pullback.fst b.openTorsor.π d.1) ≫
              b.openTorsor.eps).w.symm) ≫ covE } :=
    fun d =>
      let ψ : E_q ⟶ b.openTorsor.E := d.2.u ≫ Limits.pullback.fst b.openTorsor.π d.1
      let φ : E_q ⟶ V_b := ψ ≫ b.openTorsor.eps
      have hψ_mod : IsModHom G ψ := by
        let x_b := QuotientStack.pullbackObj d.1 b.torsorObject
        letI : ModObj G x_b.E := x_b.act
        letI : ModObj G (Limits.pullback b.openTorsor.π d.1) := x_b.act
        letI : IsModHom G d.2.u := d.2.equivariant
        have hp_mod : IsModHom G (Limits.pullback.fst b.openTorsor.π d.1 : x_b.E ⟶ b.openTorsor.E) :=
          ⟨Limits.pullback.lift_fst _ _ _⟩
        exact ⟨by
          calc γ[G, E_q] ≫ ψ
              = (γ[G, E_q] ≫ d.2.u) ≫ Limits.pullback.fst b.openTorsor.π d.1 := (Category.assoc _ _ _).symm
            _ = ((G ◁ d.2.u) ≫ γ[G, x_b.E]) ≫ Limits.pullback.fst b.openTorsor.π d.1 :=
                congrArg (· ≫ _) d.2.equivariant.smul_hom
            _ = (G ◁ d.2.u) ≫ (γ[G, x_b.E] ≫ Limits.pullback.fst b.openTorsor.π d.1) := Category.assoc _ _ _
            _ = (G ◁ d.2.u) ≫ ((G ◁ Limits.pullback.fst b.openTorsor.π d.1) ≫ γ[G, b.openTorsor.E]) :=
                congrArg ((G ◁ d.2.u) ≫ ·) hp_mod.smul_hom
            _ = ((G ◁ d.2.u) ≫ (G ◁ Limits.pullback.fst b.openTorsor.π d.1)) ≫ γ[G, b.openTorsor.E] :=
                (Category.assoc _ _ _).symm
            _ = (G ◁ ψ) ≫ γ[G, b.openTorsor.E] :=
                congrArg (· ≫ γ[G, b.openTorsor.E]) (whiskerLeft_comp G d.2.u _).symm⟩
      have hφ_mod : IsModHom G φ :=
        ⟨by
          calc γ[G, E_q] ≫ φ
              = (γ[G, E_q] ≫ ψ) ≫ b.openTorsor.eps := (Category.assoc _ _ _).symm
            _ = ((G ◁ ψ) ≫ γ[G, b.openTorsor.E]) ≫ b.openTorsor.eps :=
                congrArg (· ≫ b.openTorsor.eps) hψ_mod.smul_hom
            _ = (G ◁ ψ) ≫ (γ[G, b.openTorsor.E] ≫ b.openTorsor.eps) := Category.assoc _ _ _
            _ = (G ◁ ψ) ≫ ((G ◁ b.openTorsor.eps) ≫ γ[G, V_b]) :=
                congrArg ((G ◁ ψ) ≫ ·) b.openTorsor.isEquivariant.smul_hom
            _ = ((G ◁ ψ) ≫ (G ◁ b.openTorsor.eps)) ≫ γ[G, V_b] := (Category.assoc _ _ _).symm
            _ = (G ◁ φ) ≫ γ[G, V_b] :=
                congrArg (· ≫ γ[G, V_b]) (whiskerLeft_comp G ψ b.openTorsor.eps).symm⟩
      let σ_Eq : E_q.left ⟶ E_Ba.left :=
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ.left
          (by rw [p₁.w, φ.w]) ≫ covE
      let σ_left : T ⟶ E_Ba.left :=
        EffectiveEpi.desc p₂.left σ_Eq (fun {W} f₁ f₂ hf => by
          obtain ⟨g, hg⟩ := hdiff_Eq f₁ f₂ hf
          have hqW : (f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom =
              (f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom) := by simp only [Category.assoc]
          have hf₁_p₁ : (f₁ ≫ p₁.left) ≫ a.openTorsor.π.left = f₁ ≫ p₂.left ≫ q := by
            rw [Category.assoc, hp_comm]
          have hf₂_p₁ : (f₂ ≫ p₁.left) ≫ a.openTorsor.π.left = f₁ ≫ p₂.left ≫ q := by
            rw [Category.assoc, hp_comm, ← Category.assoc, ← hf, Category.assoc]
          have hf₁_p₁_w : (f₁ ≫ p₁.left) ≫ a.openTorsor.E.hom =
              (Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom)).hom := by
            calc (f₁ ≫ p₁.left) ≫ a.openTorsor.E.hom
                = (f₁ ≫ p₁.left) ≫ a.openTorsor.π.left ≫ a.quotient.hom :=
                  congrArg (_ ≫ ·) a.openTorsor.π.w.symm
              _ = ((f₁ ≫ p₁.left) ≫ a.openTorsor.π.left) ≫ a.quotient.hom := (Category.assoc _ _ _).symm
              _ = (f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom := congrArg (· ≫ a.quotient.hom) hf₁_p₁
          have hf₂_p₁_w : (f₂ ≫ p₁.left) ≫ a.openTorsor.E.hom =
              (Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom)).hom := by
            calc (f₂ ≫ p₁.left) ≫ a.openTorsor.E.hom
                = (f₂ ≫ p₁.left) ≫ a.openTorsor.π.left ≫ a.quotient.hom :=
                  congrArg (_ ≫ ·) a.openTorsor.π.w.symm
              _ = ((f₂ ≫ p₁.left) ≫ a.openTorsor.π.left) ≫ a.quotient.hom := (Category.assoc _ _ _).symm
              _ = (f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom := congrArg (· ≫ a.quotient.hom) hf₂_p₁
          have hf₁_φ_w : (f₁ ≫ φ.left) ≫ V_b.hom =
              (Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom)).hom := by
            calc (f₁ ≫ φ.left) ≫ V_b.hom
                = f₁ ≫ φ.left ≫ V_b.hom := Category.assoc _ _ _
              _ = f₁ ≫ E_q.hom := by rw [φ.w]
              _ = f₁ ≫ p₂.left ≫ (q ≫ a.quotient.hom) := congrArg (f₁ ≫ ·) p₂.w.symm
              _ = (f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom := by simp only [Category.assoc]
          have hf₂_φ_w : (f₂ ≫ φ.left) ≫ V_b.hom =
              (Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom)).hom := by
            calc (f₂ ≫ φ.left) ≫ V_b.hom
                = f₂ ≫ φ.left ≫ V_b.hom := Category.assoc _ _ _
              _ = f₂ ≫ E_q.hom := by rw [φ.w]
              _ = f₂ ≫ p₂.left ≫ (q ≫ a.quotient.hom) := congrArg (f₂ ≫ ·) p₂.w.symm
              _ = (f₂ ≫ p₂.left) ≫ (q ≫ a.quotient.hom) := (Category.assoc _ _ _).symm
              _ = (f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom) := congrArg (· ≫ _) hf.symm
              _ = (f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom := hqW.symm
          let g' : Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ G :=
            Over.homMk g.left (g.w.trans hqW.symm)
          have hg_p₁ : CartesianMonoidalCategory.lift g'
              (Over.homMk (f₁ ≫ p₁.left) hf₁_p₁_w :
                Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫
                γ[G, a.openTorsor.E] =
              (Over.homMk (f₂ ≫ p₁.left) hf₂_p₁_w :
                Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ a.openTorsor.E) := by
            have h1 : (CartesianMonoidalCategory.lift g
                (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
                  Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ (G ◁ p₁)) ≫
                γ[G, a.openTorsor.E] =
                (Over.homMk f₂ (by rw [← p₂.w, ← Category.assoc, hf]; rfl) :
                  Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ p₁ := by
              calc _ = CartesianMonoidalCategory.lift g _ ≫ ((G ◁ p₁) ≫ γ[G, a.openTorsor.E]) :=
                    Category.assoc _ _ _
                _ = CartesianMonoidalCategory.lift g _ ≫ (γ[G, E_q] ≫ p₁) :=
                    congrArg (_ ≫ ·) hp₁_mod.smul_hom.symm
                _ = (CartesianMonoidalCategory.lift g _ ≫ γ[G, E_q]) ≫ p₁ := (Category.assoc _ _ _).symm
                _ = _ := congrArg (· ≫ p₁) hg
            have h2 : (CartesianMonoidalCategory.lift g
                (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
                  Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ (G ◁ p₁)).left =
                (CartesianMonoidalCategory.lift g'
                  (Over.homMk (f₁ ≫ p₁.left) hf₁_p₁_w :
                    Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ a.openTorsor.E)).left := by
              have hOver : (Over.homMk (𝟙 W) (by erw [Category.id_comp]; exact hqW.symm) :
                    Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶
                    Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom))) ≫
                  (CartesianMonoidalCategory.lift g
                    (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
                      Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ (G ◁ p₁)) =
                  CartesianMonoidalCategory.lift g'
                    (Over.homMk (f₁ ≫ p₁.left) hf₁_p₁_w :
                      Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ a.openTorsor.E) := by
                apply CartesianMonoidalCategory.hom_ext
                · apply Over.OverMorphism.ext; simp [g']
                · apply Over.OverMorphism.ext; simp
              have hl := congrArg CommaMorphism.left hOver
              simp only [Over.comp_left, Over.homMk_left] at hl
              erw [Category.id_comp] at hl
              exact hl
            apply Over.OverMorphism.ext
            have h1l := congrArg CommaMorphism.left h1
            simp only [Over.comp_left, Over.homMk_left] at h1l ⊢
            rw [← h2]
            exact h1l
          have hg_φ : CartesianMonoidalCategory.lift g'
              (Over.homMk (f₁ ≫ φ.left) hf₁_φ_w :
                Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ V_b) ≫ γ[G, V_b] =
              (Over.homMk (f₂ ≫ φ.left) hf₂_φ_w :
                Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ V_b) := by
            have h1 : (CartesianMonoidalCategory.lift g
                (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
                  Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ (G ◁ φ)) ≫
                γ[G, V_b] =
                (Over.homMk f₂ (by rw [← p₂.w, ← Category.assoc, hf]; rfl) :
                  Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ φ := by
              calc _ = CartesianMonoidalCategory.lift g _ ≫ ((G ◁ φ) ≫ γ[G, V_b]) :=
                    Category.assoc _ _ _
                _ = CartesianMonoidalCategory.lift g _ ≫ (γ[G, E_q] ≫ φ) :=
                    congrArg (_ ≫ ·) hφ_mod.smul_hom.symm
                _ = (CartesianMonoidalCategory.lift g _ ≫ γ[G, E_q]) ≫ φ := (Category.assoc _ _ _).symm
                _ = _ := congrArg (· ≫ φ) hg
            have h2 : (CartesianMonoidalCategory.lift g
                (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
                  Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ (G ◁ φ)).left =
                (CartesianMonoidalCategory.lift g'
                  (Over.homMk (f₁ ≫ φ.left) hf₁_φ_w :
                    Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ V_b)).left := by
              have hOver : (Over.homMk (𝟙 W) (by erw [Category.id_comp]; exact hqW.symm) :
                    Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶
                    Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom))) ≫
                  (CartesianMonoidalCategory.lift g
                    (Over.homMk f₁ (by rw [← p₂.w, ← Category.assoc]; rfl) :
                      Over.mk ((f₁ ≫ p₂.left) ≫ (q ≫ a.quotient.hom)) ⟶ E_q) ≫ (G ◁ φ)) =
                  CartesianMonoidalCategory.lift g'
                    (Over.homMk (f₁ ≫ φ.left) hf₁_φ_w :
                      Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ V_b) := by
                apply CartesianMonoidalCategory.hom_ext
                · apply Over.OverMorphism.ext; simp [g']
                · apply Over.OverMorphism.ext; simp
              have hl := congrArg CommaMorphism.left hOver
              simp only [Over.comp_left, Over.homMk_left] at hl
              erw [Category.id_comp] at hl
              exact hl
            apply Over.OverMorphism.ext
            have h1l := congrArg CommaMorphism.left h1
            simp only [Over.comp_left, Over.homMk_left] at h1l ⊢
            rw [← h2]
            exact h1l
          have heq := hcov_equiv hf₁_p₁ hf₂_p₁ g' hg_p₁
            (Over.homMk (f₁ ≫ φ.left) hf₁_φ_w :
              Over.mk ((f₁ ≫ p₂.left ≫ q) ≫ a.quotient.hom) ⟶ V_b)
          rw [hg_φ] at heq
          dsimp only [σ_Eq]
          rw [← Category.assoc, ← Category.assoc]
          have hL : f₁ ≫ Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ.left
              (by rw [p₁.w, φ.w]) =
              Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) (f₁ ≫ p₁.left)
                (f₁ ≫ φ.left)
                (by rw [Category.assoc, p₁.w, Category.assoc, φ.w]) := by
            apply Limits.pullback.hom_ext <;> simp
          have hR : f₂ ≫ Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ.left
              (by rw [p₁.w, φ.w]) =
              Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) (f₂ ≫ p₁.left)
                (f₂ ≫ φ.left)
                (by rw [Category.assoc, p₁.w, Category.assoc, φ.w]) := by
            apply Limits.pullback.hom_ext <;> simp
          rw [hL, hR]
          exact heq)
      have hσ_fac : p₂.left ≫ σ_left = σ_Eq := EffectiveEpi.fac p₂.left σ_Eq _
      let σ : Over.mk q ⟶ E_Ba := Over.homMk σ_left (by
        apply (cancel_epi p₂.left).mp
        rw [← Category.assoc, hσ_fac]
        dsimp only [σ_Eq]
        rw [Category.assoc, hcovE_comm, Limits.pullback.lift_fst_assoc, hp_comm]; rfl)
      have hσ_avoid : Set.range σ.left.base ⊆ Z_Baᶜ := by
        rintro _ ⟨t, rfl⟩ hmem
        obtain ⟨x, hx⟩ := p₂.left.surjective t
        have hmem' : (Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ.left
            (by rw [p₁.w, φ.w]) ≫ covE).base x ∈ Z_Ba := by
          change σ_Eq.base x ∈ Z_Ba
          rw [← hσ_fac]
          change σ.left.base (p₂.left.base x) ∈ Z_Ba
          rw [hx]; exact hmem
        have hmem'' : (Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ.left
            (by rw [p₁.w, φ.w])).base x ∈
            (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base ⁻¹' Z_b := by
          rw [← hZ_preimage]; exact hmem'
        change (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base _ ∉ _ at hmem''
        rw [← ContinuousMap.comp_apply, ← TopCat.hom_comp, ← Scheme.Hom.comp_base,
          Limits.pullback.lift_snd] at hmem''
        exact hmem'' ⟨ψ.left.base x, rfl⟩
      ⟨σ, hσ_avoid, hσ_fac⟩
  let ofData : Data → { σ : Over.mk q ⟶ E_Ba // Set.range σ.left.base ⊆ Z_Baᶜ } :=
    fun d => ⟨(ofData_full d).val, (ofData_full d).property.1⟩
  refine ⟨toData, ofData, ?_, ?_, ?_⟩
  · intro σ hσ
    apply Over.OverMorphism.ext
    apply (cancel_epi p₂.left).mp
    change p₂.left ≫ (ofData_full (toData σ hσ)).val.left = p₂.left ≫ σ.left
    have hfac := (ofData_full (toData σ hσ)).property.2
    rw [hfac]
    have hφ_eq := (toData_full σ hσ).property.1
    have hφ_left := congrArg CommaMorphism.left hφ_eq
    have hcov_orig := hcov_lift p₁.left hp_comm
      (totalSpaceHomEquiv ℱ (Over.mk (p₂.left ≫ q))
        (Over.homMk (p₂.left ≫ σ.left) (by rw [Category.assoc]; exact congrArg (p₂.left ≫ ·) σ.w)))
    rw [Equiv.symm_apply_apply] at hcov_orig
    have hEq_hom : E_q.hom = (p₂.left ≫ q) ≫ a.quotient.hom := by
      rw [Category.assoc, ← p₂.w]; rfl
    have hlift_eq : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left
        (((toData σ hσ).2.u ≫ Limits.pullback.fst b.openTorsor.π (toData σ hσ).1) ≫
          b.openTorsor.eps).left
        (p₁.w.trans (((toData σ hσ).2.u ≫ Limits.pullback.fst b.openTorsor.π (toData σ hσ).1) ≫
          b.openTorsor.eps).w.symm) =
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left
          (AffineSpace.homOfVector ((p₂.left ≫ q) ≫ a.quotient.hom)
            (coords p₁.left hp_comm
              (totalSpaceHomEquiv ℱ (Over.mk (p₂.left ≫ q))
                (Over.homMk (p₂.left ≫ σ.left) (by rw [Category.assoc]; exact congrArg (p₂.left ≫ ·) σ.w)))))
          (by rw [p₁.w, hEq_hom]; exact (AffineSpace.homOfVector_over _ _).symm) := by
      apply Limits.pullback.hom_ext
      · simp
      · rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd]
        exact hφ_left.trans (congrArg (fun h => AffineSpace.homOfVector h _) hEq_hom)
    rw [hlift_eq]
    exact hcov_orig
  · intro d
    rcases d with ⟨t_b, θ⟩
    let σ := (ofData ⟨t_b, θ⟩).val
    let hσ := (ofData ⟨t_b, θ⟩).property
    let ψ_orig : E_q ⟶ b.openTorsor.E := θ.u ≫ Limits.pullback.fst b.openTorsor.π t_b
    let φ_orig : E_q ⟶ V_b := ψ_orig ≫ b.openTorsor.eps
    have hfac_σ : p₂.left ≫ σ.left =
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ_orig.left
          (by rw [p₁.w, φ_orig.w]) ≫ covE :=
      (ofData_full ⟨t_b, θ⟩).property.2
    let φ_new : E_q ⟶ V_b :=
      Over.homMk (AffineSpace.homOfVector E_q.hom (coords p₁.left hp_comm
        (totalSpaceHomEquiv ℱ (Over.mk (p₂.left ≫ q))
          (Over.homMk (p₂.left ≫ σ.left) (by rw [Category.assoc]; exact congrArg (p₂.left ≫ ·) σ.w)))))
        (AffineSpace.homOfVector_over _ _)
    have hφ_new_cov : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left
        φ_new.left (by rw [p₁.w, φ_new.w]) ≫ covE = p₂.left ≫ σ.left := by
      have h1 := hcov_lift p₁.left hp_comm
        (totalSpaceHomEquiv ℱ (Over.mk (p₂.left ≫ q))
          (Over.homMk (p₂.left ≫ σ.left) (by rw [Category.assoc]; exact congrArg (p₂.left ≫ ·) σ.w)))
      rw [Equiv.symm_apply_apply] at h1
      have hEq_hom : E_q.hom = (p₂.left ≫ q) ≫ a.quotient.hom := by
        rw [Category.assoc, ← p₂.w]; rfl
      have hφ_left : φ_new.left =
          AffineSpace.homOfVector ((p₂.left ≫ q) ≫ a.quotient.hom) _ :=
        congrArg (fun h => AffineSpace.homOfVector h _) hEq_hom
      simpa only [hφ_left, Over.homMk_left] using h1
    have hφ_eq : φ_new = φ_orig := by
      have hlift : Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ_new.left
            (by rw [p₁.w, φ_new.w]) =
          Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) p₁.left φ_orig.left
            (by rw [p₁.w, φ_orig.w]) := by
        apply hsq.hom_ext
        · rw [hφ_new_cov, hfac_σ]
        · simp
      apply Over.OverMorphism.ext
      have hsnd := congrArg (· ≫ Limits.pullback.snd a.openTorsor.E.hom V_b.hom) hlift
      simpa using hsnd
    let ψ_new : E_q ⟶ b.openTorsor.E :=
      (toData σ hσ).2.u ≫ Limits.pullback.fst b.openTorsor.π (toData σ hσ).1
    have hψ_eq : ψ_new = ψ_orig := by
      haveI : Mono b.openTorsor.eps := by
        refine ⟨fun {Z} h₁ h₂ hh => ?_⟩
        apply Over.OverMorphism.ext
        exact (cancel_mono b.openTorsor.eps.left).mp (congrArg CommaMorphism.left hh)
      apply (cancel_mono b.openTorsor.eps).mp
      have h1 : ψ_new ≫ b.openTorsor.eps = φ_new := (toData_full σ hσ).property.1
      exact h1.trans hφ_eq
    have ht_eq : (toData σ hσ).1 = t_b := by
      apply Over.OverMorphism.ext
      apply (cancel_epi p₂.left).mp
      have h1 : p₂.left ≫ (toData σ hσ).1.left = ψ_new.left ≫ b.openTorsor.π.left :=
        (toData_full σ hσ).property.2
      have h2 : p₂.left ≫ t_b.left = ψ_orig.left ≫ b.openTorsor.π.left := by
        have hcond := congrArg CommaMorphism.left
          (Limits.pullback.condition (f := b.openTorsor.π) (g := t_b))
        have hover := congrArg CommaMorphism.left θ.overT
        calc p₂.left ≫ t_b.left
            = (θ.u.left ≫ (Limits.pullback.snd b.openTorsor.π t_b).left) ≫ t_b.left :=
              congrArg (· ≫ t_b.left) hover.symm
          _ = θ.u.left ≫ (Limits.pullback.snd b.openTorsor.π t_b ≫ t_b).left := Category.assoc _ _ _
          _ = θ.u.left ≫ (Limits.pullback.fst b.openTorsor.π t_b ≫ b.openTorsor.π).left :=
              congrArg (θ.u.left ≫ ·) hcond.symm
          _ = ψ_orig.left ≫ b.openTorsor.π.left := (Category.assoc _ _ _).symm
      rw [h1, h2, hψ_eq]
    have hsigma_eq : ∀ (d₁ d₂ : Data) (ht : d₁.1 = d₂.1),
        d₁.2.u ≫ Limits.pullback.fst b.openTorsor.π d₁.1 =
          d₂.2.u ≫ Limits.pullback.fst b.openTorsor.π d₂.1 → d₁ = d₂ := by
      rintro ⟨t₁, θ₁⟩ ⟨t₂, θ₂⟩ rfl hψ
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply QuotientStackHom.ext
      apply Limits.pullback.hom_ext
      · exact hψ
      · exact θ₁.overT.trans θ₂.overT.symm
    exact hsigma_eq (toData σ hσ) ⟨t_b, θ⟩ ht_eq hψ_eq
  · intro d
    exact (ofData_full d).property.2.symm

/-- Associated vector bundle total space `E_Ba` over `a.quotient`, its pullback trivialization
`covE : a.openTorsor.E ×_K V_b ⟶ E_Ba`, the closed complement locus `Z_Ba ⊆ E_Ba` whose preimage
under `covE` is `a.openTorsor.E ×_K (Set.range b.openTorsor.eps)ᶜ`, and the canonical bijection
between sections of `E_Ba` over `q : T ⟶ a.quotient` avoiding `Z_Ba` and pairs `(t_b, θ)`
consisting of `t_b : T ⟶ b.quotient` and a `G`-torsor isomorphism `q^* P_a ≅ t_b^* P_b`. -/
@[blueprint "eg_pair_associated_bundle_points"]
theorem associatedVectorBundle_openComplement
    {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {c_a c_b : ℕ}
    (a : EdidinGrahamGoodPair G c_a) (b : EdidinGrahamGoodPair G c_b) :
    let S := Spec (CommRingCat.of K)
    let I := ULift.{u} (Fin b.dimension)
    let V_b := Over.mk ((AffineSpace I S) ↘ S)
    letI := a.action
    letI := a.openTorsor.act
    letI := b.action
    letI := b.openTorsor.act
    ∃ (ℱ : FiniteLocallyFreeSheaf a.quotient.left)
      (covE : Limits.pullback a.openTorsor.E.hom V_b.hom ⟶
        ((MorphismProperty.Over.forget _ _ a.quotient.left).obj
          ((totalSpaceScheme a.quotient.left).obj ℱ)).left)
      (Z_Ba : Set ((MorphismProperty.Over.forget _ _ a.quotient.left).obj
          ((totalSpaceScheme a.quotient.left).obj ℱ)).left),
      (∀ x : a.quotient.left, FiniteLocallyFreeSheaf.rank ℱ x = b.dimension) ∧
      IsPullback covE (Limits.pullback.fst a.openTorsor.E.hom V_b.hom)
        ((MorphismProperty.Over.forget _ _ a.quotient.left).obj
          ((totalSpaceScheme a.quotient.left).obj ℱ)).hom
        a.openTorsor.π.left ∧
      IsClosed Z_Ba ∧
      covE.base ⁻¹' Z_Ba =
        (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).base ⁻¹'
          (Set.range b.openTorsor.eps.left)ᶜ ∧
      (∀ (T : Scheme.{u}) (q : T ⟶ a.quotient.left),
        let qOver : Over.mk (q ≫ a.quotient.hom) ⟶ a.quotient := Over.homMk q rfl
        let Data := Σ (t_b : Over.mk (q ≫ a.quotient.hom) ⟶ b.quotient),
          QuotientStackHom (QuotientStack.pullbackObj qOver a.torsorObject)
            (QuotientStack.pullbackObj t_b b.torsorObject)
        ∃ (toData : ∀ (σ : Over.mk q ⟶
              (MorphismProperty.Over.forget _ _ a.quotient.left).obj
                ((totalSpaceScheme a.quotient.left).obj ℱ)),
            Set.range σ.left.base ⊆ Z_Baᶜ → Data)
          (ofData : Data →
            { σ : Over.mk q ⟶
              (MorphismProperty.Over.forget _ _ a.quotient.left).obj
                ((totalSpaceScheme a.quotient.left).obj ℱ) // Set.range σ.left.base ⊆ Z_Baᶜ }),
          (∀ σ hσ, (ofData (toData σ hσ)).val = σ) ∧
          (∀ d, toData (ofData d).val (ofData d).property = d) ∧
          (∀ (d : Data),
            let φ := (d.2.u ≫ Limits.pullback.fst b.openTorsor.π d.1) ≫ b.openTorsor.eps
            Limits.pullback.lift
                (Limits.pullback.fst a.openTorsor.π qOver).left φ.left
                (by exact (Limits.pullback.fst a.openTorsor.π qOver).w.trans φ.w.symm) ≫
              covE =
            (Limits.pullback.snd a.openTorsor.π qOver).left ≫ (ofData d).val.left)) := by
  classical
  let S := Spec (CommRingCat.of K)
  let I := ULift.{u} (Fin b.dimension)
  let V_b : Over S := Over.mk ((AffineSpace I S) ↘ S)
  let _ := a.action
  let _ : ModObj G a.openTorsor.E := a.openTorsor.act
  let _ : ModObj G V_b := b.action
  let _ : ModObj G b.openTorsor.E := b.openTorsor.act
  let _ : IsFppfGTorsor a.openTorsor.π := a.openTorsor.isTorsor
  let _ : IsFppfGTorsor b.openTorsor.π := b.openTorsor.isTorsor
  let _ : IsOpenImmersion b.openTorsor.eps.left := b.isOpen
  obtain ⟨ℱ, triv, hrank, hequiv⟩ := associatedVectorBundle_exists a b
  let E_Ba : Over a.quotient.left :=
    (MorphismProperty.Over.forget _ _ a.quotient.left).obj
      ((totalSpaceScheme a.quotient.left).obj ℱ)
  let coordsOf : ∀ {X : Over S}, (X ⟶ V_b) → (I → Γ(X.left, ⊤)) :=
    fun {X} v i => v.left.appTop (AffineSpace.coord S i)
  let ofCoords : ∀ {X : Over S}, (I → Γ(X.left, ⊤)) → (X ⟶ V_b) :=
    fun {X} v => Over.homMk (AffineSpace.homOfVector X.hom v) (AffineSpace.homOfVector_over _ _)
  have ofCoords_coords : ∀ {X : Over S} (v : X ⟶ V_b), ofCoords (coordsOf v) = v := by
    intro X v
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (AffineSpace.homOfVector_over X.hom (coordsOf v)).trans v.w.symm
    · intro i
      exact AffineSpace.homOfVector_appTop_coord X.hom (coordsOf v) i
  -- Step 1: Identify `a.openTorsor.E ×_S V_b` with `AffineSpace I a.openTorsor.E.left` over `E_a`.
  let isoAff : Limits.pullback a.openTorsor.E.hom V_b.hom ≅
      AffineSpace I a.openTorsor.E.left :=
    { hom := AffineSpace.homOfVector (Limits.pullback.fst a.openTorsor.E.hom V_b.hom)
        (fun i => (Limits.pullback.snd a.openTorsor.E.hom V_b.hom).appTop (AffineSpace.coord S i))
      inv := Limits.pullback.lift
        ((AffineSpace I a.openTorsor.E.left) ↘ a.openTorsor.E.left)
        (AffineSpace.homOfVector
          (((AffineSpace I a.openTorsor.E.left) ↘ a.openTorsor.E.left) ≫ a.openTorsor.E.hom)
          (fun i => AffineSpace.coord a.openTorsor.E.left i))
        (by exact (AffineSpace.homOfVector_over _ _).symm)
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
          exact AffineSpace.homOfVector_over _ _
        · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
          apply AffineSpace.hom_ext
          · rw [Category.assoc, AffineSpace.homOfVector_over,
              ← Category.assoc, AffineSpace.homOfVector_over]
            exact Limits.pullback.condition
          · intro i
            rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
              AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
            rfl
      inv_hom_id := by
        apply AffineSpace.hom_ext
        · rw [Category.assoc,
            AffineSpace.homOfVector_over (Limits.pullback.fst a.openTorsor.E.hom V_b.hom),
            Limits.pullback.lift_fst, Category.id_comp]
        · intro i
          rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
            AffineSpace.homOfVector_appTop_coord]
          change (Scheme.Hom.appTop (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _))
            (AffineSpace.coord S i) = _
          rw [Limits.pullback.lift_snd, AffineSpace.homOfVector_appTop_coord]
          rfl }
  have isoAff_hom_over : isoAff.hom ≫ (affineSpaceOver a.openTorsor.E.left I).hom =
      Limits.pullback.fst a.openTorsor.E.hom V_b.hom :=
    AffineSpace.homOfVector_over _ _
  -- Step 2: Build `covE : a.openTorsor.E ×_S V_b ⟶ E_Ba.left` and prove it is the pullback square.
  let trivFLF : (FiniteLocallyFreeSheaf.pullback a.openTorsor.π.left).obj ℱ ≅
      FiniteLocallyFreeSheaf.free a.openTorsor.E.left I :=
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.openTorsor.π.left ℱ) ≪≫ triv)
  let eTotTriv : (totalSpaceScheme a.openTorsor.E.left).obj
      ((FiniteLocallyFreeSheaf.pullback a.openTorsor.π.left).obj ℱ) ≅
      affineSpaceOver a.openTorsor.E.left I :=
    (totalSpaceScheme a.openTorsor.E.left).mapIso trivFLF ≪≫
      totalSpaceFreeIso a.openTorsor.E.left I
  let covE : Limits.pullback a.openTorsor.E.hom V_b.hom ⟶ E_Ba.left :=
    isoAff.hom ≫ eTotTriv.inv.left ≫ (totalSpacePullbackFst a.openTorsor.π.left ℱ).left
  let eBaseIso : Limits.pullback a.openTorsor.E.hom V_b.hom ≅
      Limits.pullback E_Ba.hom a.openTorsor.π.left :=
    isoAff ≪≫
      { hom := eTotTriv.inv.left
        inv := eTotTriv.hom.left
        hom_inv_id := congrArg (fun f => f.left) eTotTriv.inv_hom_id
        inv_hom_id := congrArg (fun f => f.left) eTotTriv.hom_inv_id } ≪≫
      { hom := ((totalSpaceSchemeBaseChangeIso a.openTorsor.π.left).hom.app ℱ).left
        inv := ((totalSpaceSchemeBaseChangeIso a.openTorsor.π.left).inv.app ℱ).left
        hom_inv_id := congrArg (fun f => f.left)
          ((totalSpaceSchemeBaseChangeIso a.openTorsor.π.left).app ℱ).hom_inv_id
        inv_hom_id := congrArg (fun f => f.left)
          ((totalSpaceSchemeBaseChangeIso a.openTorsor.π.left).app ℱ).inv_hom_id }
  have heBase_fst : eBaseIso.hom ≫ Limits.pullback.fst E_Ba.hom a.openTorsor.π.left = covE := by
    dsimp only [eBaseIso, covE, Iso.trans_hom]
    rw [Category.assoc, Category.assoc]
    erw [totalSpaceSchemeBaseChangeIso_hom_app_left_fst a.openTorsor.π.left ℱ]
  have heBase_snd : eBaseIso.hom ≫ Limits.pullback.snd E_Ba.hom a.openTorsor.π.left =
      Limits.pullback.fst a.openTorsor.E.hom V_b.hom := by
    dsimp only [eBaseIso, Iso.trans_hom]
    have h1 : ((totalSpaceSchemeBaseChangeIso a.openTorsor.π.left).hom.app ℱ).left ≫
        Limits.pullback.snd E_Ba.hom a.openTorsor.π.left =
        ((totalSpaceScheme a.openTorsor.E.left).obj
          ((FiniteLocallyFreeSheaf.pullback a.openTorsor.π.left).obj ℱ)).hom :=
      ((totalSpaceSchemeBaseChangeIso a.openTorsor.π.left).hom.app ℱ).w
    have h2 : eTotTriv.inv.left ≫
        ((totalSpaceScheme a.openTorsor.E.left).obj
          ((FiniteLocallyFreeSheaf.pullback a.openTorsor.π.left).obj ℱ)).hom =
        (affineSpaceOver a.openTorsor.E.left I).hom := eTotTriv.inv.w
    rw [Category.assoc, Category.assoc, h1, h2, isoAff_hom_over]
  have hcovE_comm : covE ≫ E_Ba.hom =
      Limits.pullback.fst a.openTorsor.E.hom V_b.hom ≫ a.openTorsor.π.left := by
    rw [← heBase_fst, ← heBase_snd, Category.assoc, Category.assoc, Limits.pullback.condition]
  have hsq : IsPullback covE (Limits.pullback.fst a.openTorsor.E.hom V_b.hom)
      E_Ba.hom a.openTorsor.π.left :=
    IsPullback.of_iso_pullback ⟨hcovE_comm⟩ eBaseIso heBase_fst heBase_snd
  -- Step 3: Lifting formula `pullback.lift f (ofCoords (coords f hf s)) ≫ covE = σ.left`.
  let coords : ∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left} (f : Y ⟶ a.openTorsor.E.left)
      (_hf : f ≫ a.openTorsor.π.left = q),
      (𝟙_ Y.Modules ⟶ (Scheme.Modules.pullback q).obj ℱ.obj) → (I → Γ(Y, ⊤)) :=
    fun {Y q} f hf s =>
      FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I
        (s ≫ (Scheme.Modules.pullbackCongr hf).inv.app ℱ.obj ≫
          (Scheme.Modules.pullbackComp f a.openTorsor.π.left).inv.app ℱ.obj ≫
          (Scheme.Modules.pullback f).map triv.hom ≫
          (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom)
  have hcov_lift : ∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left}
      (f : Y ⟶ a.openTorsor.E.left) (hf : f ≫ a.openTorsor.π.left = q)
      (s : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pullback q).obj ℱ.obj),
      Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f
          (AffineSpace.homOfVector (q ≫ a.quotient.hom) (coords f hf s))
          (by erw [AffineSpace.homOfVector_over]; rw [← a.openTorsor.π.w, ← Category.assoc, hf]) ≫ covE =
        ((totalSpaceHomEquiv ℱ (Over.mk q)).symm s).left := by
    intro Y q f hf s
    subst hf
    set v : I → Γ(Y, ⊤) := coords f rfl s
    have hlift_isoAff :
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f
            (AffineSpace.homOfVector ((f ≫ a.openTorsor.π.left) ≫ a.quotient.hom) v)
            (by erw [AffineSpace.homOfVector_over]; rw [← a.openTorsor.π.w, ← Category.assoc]) ≫
          isoAff.hom = AffineSpace.homOfVector f v := by
      apply AffineSpace.hom_ext
      · rw [Category.assoc]
        exact (congrArg (_ ≫ ·) isoAff_hom_over).trans
          ((Limits.pullback.lift_fst _ _ _).trans (AffineSpace.homOfVector_over f v).symm)
      · intro i
        rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
          AffineSpace.homOfVector_appTop_coord]
        change (Scheme.Hom.appTop (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _))
          (AffineSpace.coord S i) = _
        rw [Limits.pullback.lift_snd, AffineSpace.homOfVector_appTop_coord,
          AffineSpace.homOfVector_appTop_coord]
    let s_free : 𝟙_ Y.Modules ⟶
        (Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I).obj :=
      s ≫ (Scheme.Modules.pullbackComp f a.openTorsor.π.left).inv.app ℱ.obj ≫
        (Scheme.Modules.pullback f).map triv.hom
    have hv_eq : pullbackFreeSectionsEquiv I (Over.mk f) s_free = v := by
      rw [pullbackFreeSectionsEquiv_eq_unitHomFreeEquiv]
      dsimp only [v, coords, s_free, Scheme.Modules.pullbackCongr]
      simp only [eqToIso_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.assoc]
      rfl
    let t_free : Over.mk f ⟶
        (MorphismProperty.Over.forget _ _ a.openTorsor.E.left).obj
          ((totalSpaceScheme a.openTorsor.E.left).obj
            (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I)) :=
      (totalSpaceHomEquiv (FiniteLocallyFreeSheaf.free a.openTorsor.E.left I) (Over.mk f)).symm
        s_free
    have ht_free : (totalSpaceFreeHomEquiv I (Over.mk f)).symm v = t_free := by
      apply (totalSpaceFreeHomEquiv I (Over.mk f)).injective
      rw [Equiv.apply_symm_apply, ← totalSpaceHomEquiv_trans_pullbackFreeSectionsEquiv]
      simp only [t_free, Equiv.trans_apply, Equiv.apply_symm_apply, hv_eq]
    have hstep1 : AffineSpace.homOfVector f v ≫
        (totalSpaceFreeIso a.openTorsor.E.left I).inv.left = t_free.left := by
      erw [homOfVector_comp_totalSpaceFreeIso_inv_left I (Over.mk f) v, ht_free]
    let t_pull : Over.mk f ⟶
        (MorphismProperty.Over.forget _ _ a.openTorsor.E.left).obj
          ((totalSpaceScheme a.openTorsor.E.left).obj
            ((FiniteLocallyFreeSheaf.pullback a.openTorsor.π.left).obj ℱ)) :=
      t_free ≫ (MorphismProperty.Over.forget _ _ a.openTorsor.E.left).map
        ((totalSpaceScheme a.openTorsor.E.left).map trivFLF.inv)
    have ht_pull_sec :
        totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback a.openTorsor.π.left).obj ℱ)
          (Over.mk f) t_pull =
        s ≫ (Scheme.Modules.pullbackComp f a.openTorsor.π.left).inv.app ℱ.obj ≫
          eqToHom (congrArg (Scheme.Modules.pullback f).obj
            (FiniteLocallyFreeSheaf.pullback_obj_obj a.openTorsor.π.left ℱ).symm) := by
      dsimp only [t_pull]
      rw [totalSpaceHomEquiv_comp_map]
      dsimp only [t_free]
      rw [Equiv.apply_symm_apply]
      dsimp only [s_free, trivFLF]
      simp only [ObjectProperty.isoMk_inv, Category.assoc]
      have htr : (Scheme.Modules.pullback f).map triv.hom ≫
          (Scheme.Modules.pullback f).map (triv.inv ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.openTorsor.π.left ℱ).symm) =
          eqToHom (congrArg (Scheme.Modules.pullback f).obj
            (FiniteLocallyFreeSheaf.pullback_obj_obj a.openTorsor.π.left ℱ).symm) := by
        rw [← Functor.map_comp, Iso.hom_inv_id_assoc]
        exact eqToHom_map (Scheme.Modules.pullback f) _
      erw [htr]
    have hstep2 : ((Over.map a.openTorsor.π.left).map t_pull ≫
        totalSpacePullbackFst a.openTorsor.π.left ℱ) =
        (totalSpaceHomEquiv ℱ (Over.mk (f ≫ a.openTorsor.π.left))).symm s := by
      apply (totalSpaceHomEquiv ℱ (Over.mk (f ≫ a.openTorsor.π.left))).injective
      rw [Equiv.apply_symm_apply]
      change totalSpaceHomEquiv ℱ ((Over.map a.openTorsor.π.left).obj (Over.mk f))
        ((Over.map a.openTorsor.π.left).map t_pull ≫
          totalSpacePullbackFst a.openTorsor.π.left ℱ) = s
      rw [totalSpaceHomEquiv_map_comp_totalSpacePullbackFst a.openTorsor.π.left ℱ t_pull,
        ht_pull_sec]
      dsimp only [Over.mk_hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.inv_hom_id_app, Category.comp_id]
    dsimp only [covE]
    rw [← Category.assoc, hlift_isoAff]
    have heTot : eTotTriv.inv.left =
        (totalSpaceFreeIso a.openTorsor.E.left I).inv.left ≫
          ((totalSpaceScheme a.openTorsor.E.left).map trivFLF.inv).left := rfl
    calc (AffineSpace.homOfVector f v ≫ eTotTriv.inv.left) ≫
            (totalSpacePullbackFst a.openTorsor.π.left ℱ).left
        = ((AffineSpace.homOfVector f v ≫ (totalSpaceFreeIso a.openTorsor.E.left I).inv.left) ≫
            ((totalSpaceScheme a.openTorsor.E.left).map trivFLF.inv).left) ≫
            (totalSpacePullbackFst a.openTorsor.π.left ℱ).left := by
          rw [heTot, ← Category.assoc]
      _ = t_pull.left ≫ (totalSpacePullbackFst a.openTorsor.π.left ℱ).left := by
          rw [hstep1]; rfl
      _ = ((totalSpaceHomEquiv ℱ (Over.mk (f ≫ a.openTorsor.π.left))).symm s).left :=
          congrArg CommaMorphism.left hstep2
  -- Step 4: Equivariance of `covE`.
  have hcov_equiv : ∀ {Y : Scheme.{u}} {q : Y ⟶ a.quotient.left}
      {f₁ f₂ : Y ⟶ a.openTorsor.E.left}
      (hf₁ : f₁ ≫ a.openTorsor.π.left = q) (hf₂ : f₂ ≫ a.openTorsor.π.left = q)
      (g : Over.mk (q ≫ a.quotient.hom) ⟶ G)
      (_hg : CartesianMonoidalCategory.lift g
        (Over.homMk f₁ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]; rfl) :
          Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E) ≫
          γ[G, a.openTorsor.E] =
        (Over.homMk f₂ (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂]; rfl) :
          Over.mk (q ≫ a.quotient.hom) ⟶ a.openTorsor.E))
      (w₁ : Over.mk (q ≫ a.quotient.hom) ⟶ V_b),
      let w₂ : Over.mk (q ≫ a.quotient.hom) ⟶ V_b :=
        CartesianMonoidalCategory.lift g w₁ ≫ γ[G, V_b]
      Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₁ w₁.left
          (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁, w₁.w]; rfl) ≫ covE =
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₂ w₂.left
          (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₂, w₂.w]; rfl) ≫ covE := by
    intro Y q f₁ f₂ hf₁ hf₂ g hg w₁ w₂
    let σ_left : Y ⟶ E_Ba.left :=
      Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₁ w₁.left
        (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁, w₁.w]; rfl) ≫ covE
    have hσ_w : σ_left ≫ E_Ba.hom = q := by
      dsimp only [σ_left]
      rw [Category.assoc, hcovE_comm, Limits.pullback.lift_fst_assoc, hf₁]
    let σ : Over.mk q ⟶ E_Ba := Over.homMk σ_left hσ_w
    let s : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pullback q).obj ℱ.obj :=
      totalSpaceHomEquiv ℱ (Over.mk q) σ
    have h1 := hcov_lift f₁ hf₁ s
    rw [Equiv.symm_apply_apply] at h1
    have hlift_eq1 :
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₁
            (AffineSpace.homOfVector (q ≫ a.quotient.hom) (coords f₁ hf₁ s))
            (by erw [AffineSpace.homOfVector_over]; rw [← a.openTorsor.π.w, ← Category.assoc, hf₁]) =
        Limits.pullback.lift (f := a.openTorsor.E.hom) (g := V_b.hom) f₁ w₁.left
            (by rw [← a.openTorsor.π.w, ← Category.assoc, hf₁, w₁.w]; rfl) := by
      apply hsq.hom_ext
      · exact h1
      · simp
    have hw₁_eq : ofCoords (coords f₁ hf₁ s) = w₁ := by
      apply Over.OverMorphism.ext
      have hsnd := congrArg (· ≫ Limits.pullback.snd a.openTorsor.E.hom V_b.hom) hlift_eq1
      simp only [Limits.pullback.lift_snd] at hsnd
      exact hsnd
    have hcoords₂ : coords f₂ hf₂ s = coordsOf w₂ := by
      have heq := hequiv Y q f₁ f₂ hf₁ hf₂ g hg s
      dsimp only at heq
      dsimp only [coords]
      have hw₁_eq' : Over.homMk (AffineSpace.homOfVector (q ≫ a.quotient.hom) (coords f₁ hf₁ s))
          (AffineSpace.homOfVector_over _ _) = w₁ := hw₁_eq
      rw [heq, hw₁_eq']
    have h2 := hcov_lift f₂ hf₂ s
    rw [Equiv.symm_apply_apply, hcoords₂] at h2
    have hw₂_left : AffineSpace.homOfVector (q ≫ a.quotient.hom) (coordsOf w₂) = w₂.left :=
      congrArg CommaMorphism.left (ofCoords_coords w₂)
    dsimp only [σ, σ_left, Over.homMk_left] at h2
    simpa only [hw₂_left] using h2.symm
  obtain ⟨Z_Ba, hZ_closed, hZ_preimage⟩ :=
    associatedBundle_closedZ a b ℱ covE hcovE_comm hsq hcov_equiv
  exact ⟨ℱ, covE, Z_Ba, hrank, hsq, hZ_closed, hZ_preimage,
    fun T q => associatedBundle_pointsBijection a b ℱ triv covE hcovE_comm hsq
      hcov_lift hcov_equiv Z_Ba hZ_preimage T q⟩

end HodgeAtoms.Stack
