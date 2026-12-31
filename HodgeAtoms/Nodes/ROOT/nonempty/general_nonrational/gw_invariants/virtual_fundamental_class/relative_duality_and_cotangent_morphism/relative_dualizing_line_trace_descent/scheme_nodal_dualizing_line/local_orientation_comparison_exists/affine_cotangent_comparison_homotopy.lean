module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Homotopy

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Maps induced by any two lifts between algebra extensions are homotopic.
This is the `Hom.sub` argument from Mathlib's cotangent complex, as in
`relativeAffineCotangentComparison`, applied to any maps with the prescribed terms. -/
@[blueprint "affine_cotangent_comparison_homotopy"]
theorem affineCotangentComparison_homotopy
    {R B B' : Type u} [CommRing R] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    (P : Algebra.Extension.{u} R B) (Q : Algebra.Extension.{u} R B')
    (φ ψ : P.Hom Q) :
    let hR : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (P.cotangentComplex.baseChange B')
    let dQ := ModuleCat.ofHom Q.cotangentComplex
    let CP := HomologicalComplex.double dP hR
    let CQ := HomologicalComplex.double dQ hR
    ∀ (f g : CP ⟶ CQ),
      (HomologicalComplex.doubleXIso₀ dP hR).inv ≫ f.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ hR).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') →
      (HomologicalComplex.doubleXIso₁ dP hR (by decide)).inv ≫ f.f 0 ≫
          (HomologicalComplex.doubleXIso₁ dQ hR (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') →
      (HomologicalComplex.doubleXIso₀ dP hR).inv ≫ g.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ hR).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map ψ).liftBaseChange B') →
      (HomologicalComplex.doubleXIso₁ dP hR (by decide)).inv ≫ g.f 0 ≫
          (HomologicalComplex.doubleXIso₁ dQ hR (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map ψ).liftBaseChange B') →
      Nonempty (Homotopy f g) := by
  classical
  intro hR dP dQ CP CQ f g hf₁ hf₀ hg₁ hg₀
  have term_eq {X Y M N : ModuleCat.{u} B'} (e : X ≅ M) (e' : Y ≅ N)
      (a : X ⟶ Y) (b : M ⟶ N) (h : e.inv ≫ a ≫ e'.hom = b) :
      a = e.hom ≫ b ≫ e'.inv := by
    rw [← h]
    simp [Category.assoc]
  have hf₁' := term_eq _ _ _ _ hf₁
  have hf₀' := term_eq _ _ _ _ hf₀
  have hg₁' := term_eq _ _ _ _ hg₁
  have hg₀' := term_eq _ _ _ _ hg₀
  let hsub : CP.X 0 ⟶ CQ.X (-1) :=
    (HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR (by decide)).hom ≫
      ModuleCat.ofHom ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B') ≫
      (HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom Q.cotangentComplex) hR).inv
  have hCotangentDiff :
      (Algebra.Extension.Cotangent.map φ).liftBaseChange B' -
        (Algebra.Extension.Cotangent.map ψ).liftBaseChange B' =
          ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B').comp
            (P.cotangentComplex.baseChange B') := by
    calc
      _ = (Algebra.Extension.Cotangent.map φ -
          Algebra.Extension.Cotangent.map ψ).liftBaseChange B' := by
        simp [LinearMap.liftBaseChange]
      _ = ((Algebra.Extension.Hom.sub φ ψ).comp P.cotangentComplex).liftBaseChange B' := by
        rw [Algebra.Extension.Cotangent.map_sub_map]
      _ = _ := LinearMap.liftBaseChange_comp B'
        (Algebra.Extension.Hom.sub φ ψ) P.cotangentComplex
  have hCotangentSpaceDiff :
      (Algebra.Extension.CotangentSpace.map φ).liftBaseChange B' -
        (Algebra.Extension.CotangentSpace.map ψ).liftBaseChange B' =
          Q.cotangentComplex.comp ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B') := by
    calc
      _ = (Algebra.Extension.CotangentSpace.map φ -
          Algebra.Extension.CotangentSpace.map ψ).liftBaseChange B' := by
        ext x
        induction x using TensorProduct.inductionOn with
        | tmul b y => simp [LinearMap.liftBaseChange_tmul]
        | add x y hx hy => simp [hx, hy]
      _ = ((Q.cotangentComplex.restrictScalars B).comp
          (Algebra.Extension.Hom.sub φ ψ)).liftBaseChange B' := by
        rw [Algebra.Extension.CotangentSpace.map_sub_map]
      _ = _ := (LinearMap.comp_liftBaseChange B'
        (Algebra.Extension.Hom.sub φ ψ) Q.cotangentComplex).symm
  have hCotangentCatDiff :
      ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') -
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map ψ).liftBaseChange B') =
          ModuleCat.ofHom (P.cotangentComplex.baseChange B') ≫
            ModuleCat.ofHom ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B') := by
    apply ModuleCat.hom_ext
    simpa using hCotangentDiff
  have hCotangentSpaceCatDiff :
      ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') -
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map ψ).liftBaseChange B') =
          ModuleCat.ofHom ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B') ≫
            ModuleCat.ofHom Q.cotangentComplex := by
    apply ModuleCat.hom_ext
    simpa using hCotangentSpaceDiff
  let hom : ∀ i j, CP.X i ⟶ CQ.X j := fun i j => by
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = -1
      · subst j
        exact hsub
      · exact 0
    · exact 0
  have hhom : hom 0 (-1) = hsub := by simp [hom]
  have hprevzero : prevD (-1) hom = 0 := by simp [prevD, hom, ComplexShape.up']
  have hnextzero : dNext 0 hom = 0 := by
    rw [dNext_eq hom (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
    rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.zero_comp]
  refine ⟨⟨hom, ?_, ?_⟩⟩
  · intro i j hij
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = -1
      · subst j
        exact False.elim (hij hR)
      · simp [hom, hj]
    · simp [hom, hi]
  · intro i
    by_cases hi0 : i = 0
    · subst i
      rw [hnextzero]
      simp only [zero_add]
      rw [prevD_eq hom hR, hhom]
      rw [← sub_eq_iff_eq_add]
      rw [hf₀', hg₀']
      simp [CQ, ComplexShape.up', HomologicalComplex.double_d, hsub, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [← Preadditive.comp_sub, ← Preadditive.sub_comp]
      simp only [← Category.assoc]
      apply (cancel_mono ((HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom Q.cotangentComplex) hR (by decide)).inv)).2
      simp only [Category.assoc]
      apply (cancel_epi ((HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR (by decide)).hom)).2
      simpa only [dQ, Iso.inv_hom_id_assoc] using hCotangentSpaceCatDiff
    · by_cases him1 : i = -1
      · subst i
        rw [dNext_eq hom hR, hhom, hprevzero]
        simp only [zero_add, add_zero]
        rw [← sub_eq_iff_eq_add]
        rw [hf₁', hg₁']
        simp [CP, ComplexShape.up', HomologicalComplex.double_d, hsub, Category.assoc,
          Iso.inv_hom_id_assoc]
        rw [← Preadditive.comp_sub, ← Preadditive.sub_comp]
        simp only [← Category.assoc]
        apply (cancel_mono ((HomologicalComplex.doubleXIso₀
          (ModuleCat.ofHom Q.cotangentComplex) hR).inv)).2
        simp only [Category.assoc]
        apply (cancel_epi ((HomologicalComplex.doubleXIso₀
          (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR).hom)).2
        simpa only [dP, Iso.inv_hom_id_assoc] using hCotangentCatDiff
      · exact (HomologicalComplex.isZero_double_X
          (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR i him1 hi0).eq_of_src _ _

end HodgeAtoms
