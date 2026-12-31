module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.Excisive
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.CrossRelPair
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

public section

open CategoryTheory AlgebraicTopology MonoidalCategory CartesianMonoidalCategory Topology

namespace HodgeAtoms

/-- Capping the cross product `o × x` with a class which is supported in the first factor and
takes the value one on `o` gives back `x`, after projection to the second factor. -/
@[blueprint "HodgeAtoms.capLocalization_crossCap"]
theorem capLocalization_crossCap
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p q n : ℕ) (h : p + q = n)
    (o : ((TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularHomology
      (ModuleCat.of ℚ ℚ) p : ModuleCat.{0} ℚ))
    (x : ((TopPair.ofSubset (X := TopCat.of E) ({0}ᶜ : Set E)).singularHomology
      (ModuleCat.of ℚ ℚ) q : ModuleCat.{0} ℚ))
    (β : (TopPair.ofSubset (X := TopCat.of F ⊗ TopCat.of E)
      (fst (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set F))).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
    (hmaps : Set.MapsTo (lift (𝟙 (TopCat.of F)) (TopCat.ofHom (ContinuousMap.const F (0 : E))))
      ({0}ᶜ : Set F) (fst (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set F)))
    (hβ : (((TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularKronecker ℚ p
      ((TopPair.singularCohomologyMap (TopPair.ofSubsetMap
        (lift (𝟙 (TopCat.of F)) (TopCat.ofHom (ContinuousMap.const F (0 : E)))) hmaps) p).hom
          β)).hom o : ℚ) = 1) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of E))
          (Set.mapsTo_preimage _ ({0}ᶜ : Set E))) (ModuleCat.of ℚ ℚ) q).hom
        ((TopCat.singularRelativeCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          (fst (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set F))
          (snd (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set E))
          ((isOpen_compl_singleton.preimage (fst (TopCat.of F) (TopCat.of E)).hom.continuous).preimage
            continuous_subtypeVal)
          ((isOpen_compl_singleton.preimage (snd (TopCat.of F) (TopCat.of E)).hom.continuous).preimage
            continuous_subtypeVal) p q n h β).hom
          (((TopPair.ofSubset (X := TopCat.of F ⊗ TopCat.of E)
              (fst (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set F) ∪
                snd (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set E))).singularHomologyCoefficientMap
                  (λ_ (ModuleCat.of ℚ ℚ)).hom n).hom
            ((TopCat.singularHomologyCrossRelPair (TopCat.of F) (TopCat.of E) ({0}ᶜ : Set F)
              ({0}ᶜ : Set E) (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) p q n h).hom (o ⊗ₜ[ℚ] x)))) =
      x := by
  subst h
  let incl : TopCat.of F ⟶ TopCat.of F ⊗ TopCat.of E :=
    lift (𝟙 (TopCat.of F)) (TopCat.ofHom (ContinuousMap.const F (0 : E)))
  let A : Set (TopCat.of F) := ({0}ᶜ : Set F)
  let UA : Set ↑(TopCat.of F ⊗ TopCat.of E) := fst (TopCat.of F) (TopCat.of E) ⁻¹' A
  have hfstmaps : Set.MapsTo (fst (TopCat.of F) (TopCat.of E)) UA A := Set.mapsTo_preimage _ _
  have hinclmaps : Set.MapsTo incl A UA := hmaps
  let u := (TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ) (TopPair.ofSubsetMap incl hinclmaps) p).hom β
  have hu : (TopPair.singularCohomologyMap (TopPair.ofSubsetMap
      (fst (TopCat.of F) (TopCat.of E)) hfstmaps) p).hom u = β := by
    let e := TopCat.prodHomeomorphTensorObj F E
    have hprmaps : Set.MapsTo (fst (TopCat.of F) (TopCat.of E) ≫ incl) UA UA :=
      fun w hw => hinclmaps (hfstmaps hw)
    let pr : TopPair.ofSubset UA ⟶ TopPair.ofSubset UA :=
      TopPair.ofHom (fst (TopCat.of F) (TopCat.of E) ≫ incl)
        (TopCat.ofHom ⟨hprmaps.restrict,
          (fst (TopCat.of F) (TopCat.of E) ≫ incl).hom.continuous.restrict hprmaps⟩)
        (by ext; rfl)
    have hpr : pr = TopPair.ofSubsetMap (fst (TopCat.of F) (TopCat.of E)) hfstmaps ≫
        TopPair.ofSubsetMap incl hinclmaps := by
      apply TopPair.hom_ext_of_fst
      change fst (TopCat.of F) (TopCat.of E) ≫ incl =
        TopPair.Hom.fst (TopPair.ofSubsetMap (fst (TopCat.of F) (TopCat.of E)) hfstmaps) ≫
          TopPair.Hom.fst (TopPair.ofSubsetMap incl hinclmaps)
      rw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      rfl
    -- the homotopy `(s, (w, t)) ↦ (w, s • t)`
    let Hfun : unitInterval × ↑(TopCat.of F ⊗ TopCat.of E) → ↑(TopCat.of F ⊗ TopCat.of E) :=
      fun z => e ((e.symm z.2).1, (z.1 : ℝ) • (e.symm z.2).2)
    have hH : Continuous Hfun :=
      e.continuous.comp ((continuous_fst.comp (e.symm.continuous.comp continuous_snd)).prodMk
        ((continuous_subtypeVal.comp continuous_fst).smul
          (continuous_snd.comp (e.symm.continuous.comp continuous_snd))))
    have hfstH : ∀ z, fst (TopCat.of F) (TopCat.of E) (Hfun z) =
        fst (TopCat.of F) (TopCat.of E) z.2 := by
      intro z
      have h1 : e.symm z.2 = (fst (TopCat.of F) (TopCat.of E) z.2,
          snd (TopCat.of F) (TopCat.of E) z.2) :=
        TopCat.prodHomeomorphTensorObj_symm_apply F E z.2
      have h2 := congrArg Prod.fst h1
      exact (TopCat.fst_prodHomeomorphTensorObj F E _).trans h2
    have h0 : ∀ w, Hfun (0, w) = incl (fst (TopCat.of F) (TopCat.of E) w) := by
      intro w
      apply e.symm.injective
      rw [e.symm_apply_apply]
      have h1 := TopCat.prodHomeomorphTensorObj_symm_apply F E w
      have h2 := TopCat.prodHomeomorphTensorObj_symm_apply F E
        (incl (fst (TopCat.of F) (TopCat.of E) w))
      rw [h2]
      refine Prod.ext ?_ ?_
      · change (e.symm w).1 = _
        rw [h1]
        rfl
      · change ((0 : unitInterval) : ℝ) • (e.symm w).2 = _
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul]
        rfl
    have h1' : ∀ w, Hfun (1, w) = w := by
      intro w
      change e ((e.symm w).1, ((1 : unitInterval) : ℝ) • (e.symm w).2) = w
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul]
      exact e.apply_symm_apply w
    let K : TopPair.Homotopy pr (𝟙 (TopPair.ofSubset UA)) :=
      { fst :=
          { toFun := Hfun
            continuous_toFun := hH
            map_zero_left := fun w => (h0 w).trans rfl
            map_one_left := fun w => (h1' w).trans rfl }
        snd :=
          { toFun := fun z => ⟨Hfun (z.1, z.2.1), by
              change fst (TopCat.of F) (TopCat.of E) (Hfun (z.1, z.2.1)) ∈ A
              rw [hfstH]
              exact z.2.2⟩
            continuous_toFun := by
              refine Continuous.subtype_mk (hH.comp ?_) _
              exact continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
            map_zero_left := fun w => Subtype.ext (by
              refine (h0 w.1).trans ?_
              rfl)
            map_one_left := fun w => Subtype.ext (by
              refine (h1' w.1).trans ?_
              rfl) } }
    have hK := K.congr_singularCohomologyMap (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p
    rw [hpr, TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_id] at hK
    exact ConcreteCategory.congr_hom hK β
  have hcoeff := TopCat.singularRelativeCap_coefficient_naturality
    (k := ℚ) (X := TopCat.of F ⊗ TopCat.of E)
    (u := (λ_ (ModuleCat.of ℚ ℚ)).inv)
    (u' := 𝟙 (ModuleCat.of ℚ ℚ ⊗ ModuleCat.of ℚ ℚ))
    (μ := (λ_ (ModuleCat.of ℚ ℚ)).hom) (μ' := (λ_ (ModuleCat.of ℚ ℚ)).hom)
    (a := 𝟙 _) (b := 𝟙 _) (c := (λ_ (ModuleCat.of ℚ ℚ)).hom) (v := 𝟙 _) (e := 𝟙 _)
    (by rw [Iso.hom_inv_id, id_tensorHom_id, Category.comp_id])
    (by rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp,
      Category.comp_id])
    UA (snd (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set E))
    ((isOpen_compl_singleton.preimage (fst (TopCat.of F) (TopCat.of E)).hom.continuous).preimage
      continuous_subtypeVal)
    ((isOpen_compl_singleton.preimage (snd (TopCat.of F) (TopCat.of E)).hom.continuous).preimage
      continuous_subtypeVal) p q (p + q) rfl β
  rw [TopPair.singularCohomologyChainCoefficientMap_id, TopPair.singularCohomologyValueMap_id,
    TopPair.singularHomologyCoefficientMap_id, Category.comp_id, Category.comp_id] at hcoeff
  have hmain := TopCat.singularRelativeCap_singularHomologyCrossRelPair
    (k := ℚ) (X := TopCat.of F) (Y := TopCat.of E) (A := A) (B := ({0}ᶜ : Set E))
    (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
    isOpen_compl_singleton isOpen_compl_singleton u o x
  erw [hu] at hmain
  erw [hcoeff] at hmain
  erw [hβ, one_smul] at hmain
  exact hmain

end HodgeAtoms
