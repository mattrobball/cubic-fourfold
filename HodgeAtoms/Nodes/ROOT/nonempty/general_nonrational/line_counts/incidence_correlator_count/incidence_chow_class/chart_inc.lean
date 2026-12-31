module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc.eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc.eval_public.chartInc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc.eval_public.chartInc.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w55.comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section
public import Mathlib.Algebra.Homology.ComplexShape
import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.Data.Finsupp.Weight
import TauCeti.Topology.Sheaves.Presheaf

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Yoneda identification of `I.ideal` on `chartInc r s a b`. -/
lemma chartInc_ideal_eq (F : MvPolynomial (Fin 6) ℂ) :
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := UopenP5.toScheme
    let openImmP5 : Inc ⟶ Prod := UopenP5.ι
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    ∀ (I : Inc.IdealSheafData),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      ∀ (r s a b : Fin 6) (hAff : IsAffineOpen (chartInc r s a b).opensRange),
        let R := Localization.Away (chartMinor r s a b)
        let eΓ : Γ(Inc, (chartInc r s a b).opensRange) →+* R :=
          ((chartInc r s a b).appLE (chartInc r s a b).opensRange ⊤ (fun q _ => ⟨q, rfl⟩) ≫
            (Scheme.ΓSpecIso (.of R)).hom).hom
        (I.ideal ⟨(chartInc r s a b).opensRange, hAff⟩).map eΓ =
          Ideal.span (Set.range (fun k : Fin 4 =>
            algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k)))) := by
  intro P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 coeff I hI r s a b hAff R eΓ
  let P5_std := (standardProjectiveO1 5).1
  let W55 := pullback P5_std.hom P5_std.hom
  let cmp := standardProjectiveComparison 5
  have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
    have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
      IsPullback.isoPullback_hom_fst _
    have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  let cmpW55 : W55 ⟶ Prod :=
    pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
      (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
  have hComp : chartInc r s a b ≫ openImmP5 =
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R)) ≫
        chartW55 r s ≫ cmpW55 := IsOpenImmersion.lift_fac _ _ _
  have hAppTop : ∀ {A B : Scheme.{0}} (f : A ⟶ B) (x : Γ(B, ⊤)),
      f.appLE ⊤ ⊤ le_rfl x = f.appTop x := fun f x => by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]; rfl
  let U : Inc.affineOpens := ⟨(chartInc r s a b).opensRange, hAff⟩
  have hUle : ⊤ ≤ chartInc r s a b ⁻¹ᵁ U.1 := fun q _ => ⟨q, rfl⟩
  haveI : IsIso ((chartInc r s a b).appLE U.1 ⊤ hUle) :=
    openImmersion_appLE_isIso (chartInc r s a b) hUle
  let eΓIso : Γ(Inc, U.1) ≅ CommRingCat.of R :=
    asIso ((chartInc r s a b).appLE U.1 ⊤ hUle) ≪≫ Scheme.ΓSpecIso (.of R)
  have heΓ_eq : eΓ = eΓIso.hom.hom := rfl
  let I_R : Ideal R := (I.ideal U).map eΓ
  let J : Ideal R := Ideal.span (Set.range (fun k : Fin 4 =>
    algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k))))
  have hCoords : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (ψ : R →+* A),
      (∀ c : ℂ, ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (MvPolynomial.C c)) = algebraMap ℂ A c) →
      let xA : Fin 6 → A := fun i => ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (uCoord r i))
      let yA : Fin 6 → A := fun k => ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (vCoord s k))
      have hxA : Ideal.span (Set.range xA) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨r, by simp [xA, uCoord, Fin.insertNth_apply_same]⟩) isUnit_one
      have hyA : Ideal.span (Set.range yA) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, by simp [yA, vCoord, Fin.insertNth_apply_same]⟩) isUnit_one
      (Spec.map (CommRingCat.ofHom ψ) ≫ chartInc r s a b) ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 =
        projectiveCoordinatePoint (R := ℂ) xA hxA ∧
      (Spec.map (CommRingCat.ofHom ψ) ≫ chartInc r s a b) ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 =
        projectiveCoordinatePoint (R := ℂ) yA hyA ∧
      (∀ k : Fin 4, MvPolynomial.aeval (Sum.elim xA yA) (coeff k) =
        ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k)))) := by
    intro A _ _ ψ hψC xA yA hxA hyA
    refine ⟨?_, ?_, fun k => ?_⟩
    · rw [Category.assoc, ← Category.assoc (chartInc r s a b), hComp, Category.assoc,
        Category.assoc, pullback.lift_fst, ← Category.assoc (chartW55 r s),
        (chartW55_properties r s).2.2.1]
      erw [Category.assoc, (chart_comp_properties r).2.2,
        ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact projectiveCoordinatePoint_naturality
        ((ψ.comp (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R)).comp
          (MvPolynomial.rename (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5)).toRingHom)
        (fun c => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
          exact hψC c)
        (Fin.insertNth (α := fun _ => MvPolynomial (Fin 5) ℂ) r 1 MvPolynomial.X) _ xA hxA
        (fun i => by
          dsimp only [xA, uCoord, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          congr 2
          obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove r i
          · simp [Fin.insertNth_apply_same]
          · simp [Fin.insertNth_apply_succAbove])
    · rw [Category.assoc, ← Category.assoc (chartInc r s a b), hComp, Category.assoc,
        Category.assoc, pullback.lift_snd, ← Category.assoc (chartW55 r s),
        (chartW55_properties r s).2.2.2.1]
      erw [Category.assoc, (chart_comp_properties s).2.2,
        ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact projectiveCoordinatePoint_naturality
        ((ψ.comp (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R)).comp
          (MvPolynomial.rename (Sum.inr : Fin 5 → Fin 5 ⊕ Fin 5)).toRingHom)
        (fun c => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
          exact hψC c)
        (Fin.insertNth (α := fun _ => MvPolynomial (Fin 5) ℂ) s 1 MvPolynomial.X) _ yA hyA
        (fun i => by
          dsimp only [yA, vCoord, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          congr 2
          obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove s i
          · simp [Fin.insertNth_apply_same]
          · simp [Fin.insertNth_apply_succAbove])
    · have hEq : (MvPolynomial.aeval (Sum.elim xA yA)).toRingHom =
          (ψ.comp (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R)).comp (dehomog2 r s).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simpa [dehomog2] using (hψC c).symm
        · rintro (i | j') <;> simp [xA, yA, dehomog2]
      exact RingHom.congr_fun hEq (coeff k)
  apply le_antisymm
  · let A := R ⧸ J
    let ψ : R →+* A := Ideal.Quotient.mk J
    letI : Algebra ℂ A := ((ψ.comp (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R)).comp
      (algebraMap ℂ (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).toAlgebra
    have hψC : ∀ c : ℂ, ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (MvPolynomial.C c)) = algebraMap ℂ A c :=
      fun _ => rfl
    obtain ⟨h1, h2, h3⟩ := hCoords A ψ hψC
    have hVan : ∀ k : Fin 4,
        MvPolynomial.aeval (Sum.elim
          (fun i => ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (uCoord r i)))
          (fun k => ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (vCoord s k))))
          (coeff k) = 0 := fun k => by
      rw [h3 k]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
    obtain ⟨h, hh⟩ := (hI A _ _ _ _ (Spec.map (CommRingCat.ofHom ψ) ≫ chartInc r s a b) h1 h2).mpr hVan
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    change ψ (eΓ f) = 0
    have hKer : I.subschemeι.app U.1 f = 0 := by
      rw [← RingHom.mem_ker, I.ker_subschemeι_app U]; exact hf
    have hLeComp : ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ) ≫ chartInc r s a b) ⁻¹ᵁ U.1 :=
      le_rfl.trans (Set.preimage_mono hUle)
    have hCompApp : (Spec.map (CommRingCat.ofHom ψ) ≫ chartInc r s a b).appLE U.1 ⊤ hLeComp f = 0 := by
      have hLeH : ⊤ ≤ h ⁻¹ᵁ (I.subschemeι ⁻¹ᵁ U.1) := by
        intro q _
        change I.subschemeι (h q) ∈ U.1
        rw [← Scheme.Hom.comp_apply, hh]; exact hLeComp trivial
      have hEq := congrArg (fun g => g f)
        (appLE_hom_eq_of_eq hh.symm U.1 ⊤ hLeComp (hLeH.trans (Set.preimage_mono le_rfl)))
      have hC := congrArg (fun g => g f)
        (Scheme.Hom.appLE_comp_appLE h I.subschemeι U.1 (I.subschemeι ⁻¹ᵁ U.1) ⊤ le_rfl hLeH)
      simp only [ConcreteCategory.comp_apply] at hC
      rw [hEq, ← hC]
      have hAppI : I.subschemeι.appLE U.1 (I.subschemeι ⁻¹ᵁ U.1) le_rfl f = I.subschemeι.app U.1 f := by
        simp [Scheme.Hom.appLE]
      rw [hAppI, hKer, map_zero]
    have hC2 := congrArg (fun g => g f)
      (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ψ)) (chartInc r s a b) U.1 ⊤ ⊤ hUle le_rfl)
    simp only [ConcreteCategory.comp_apply] at hC2
    rw [← hC2, hAppTop] at hCompApp
    have hInv : (chartInc r s a b).appLE U.1 ⊤ hUle f = (Scheme.ΓSpecIso (.of R)).inv (eΓ f) := by
      dsimp only [eΓ]
      exact (congrArg (fun g => g ((chartInc r s a b).appLE U.1 ⊤ hUle f))
        (Scheme.ΓSpecIso (.of R)).hom_inv_id).symm
    rw [hInv] at hCompApp
    have hNat := congrArg (fun g : CommRingCat.of R ⟶ _ => g (eΓ f))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ))
    simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hNat
    rw [← hNat] at hCompApp
    have hinj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).1
    exact hinj (hCompApp.trans (map_zero _).symm)
  · let A := R ⧸ I_R
    let ψ : R →+* A := Ideal.Quotient.mk I_R
    letI : Algebra ℂ A := ((ψ.comp (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R)).comp
      (algebraMap ℂ (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).toAlgebra
    have hψC : ∀ c : ℂ, ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (MvPolynomial.C c)) = algebraMap ℂ A c :=
      fun _ => rfl
    obtain ⟨h1, h2, h3⟩ := hCoords A ψ hψC
    let eQuot : Γ(Inc, U.1) ⧸ I.ideal U ≃+* A :=
      Ideal.quotientEquiv (I.ideal U) I_R eΓIso.commRingCatIsoToRingEquiv rfl
    let hLift : Spec (.of A) ⟶ I.subscheme :=
      Spec.map (CommRingCat.ofHom eQuot.toRingHom) ≫ I.subschemeCover.f U
    have hhLift : hLift ≫ I.subschemeι = Spec.map (CommRingCat.ofHom ψ) ≫ chartInc r s a b := by
      dsimp only [hLift]
      erw [Category.assoc, I.subschemeCover_map_subschemeι U]
      have hCharFac : chartInc r s a b = (chartInc r s a b).isoOpensRange.hom ≫ U.1.ι :=
        ((chartInc r s a b).isoOpensRange_hom_ι).symm
      rw [hCharFac, ← Category.assoc (Spec.map (CommRingCat.ofHom ψ))]
      erw [← Category.assoc]
      congr 1
      rw [← cancel_mono U.2.isoSpec.hom]
      dsimp only [Scheme.IdealSheafData.glueDataObjι, Scheme.IdealSheafData.glueDataObj]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Spec.map_comp]
      have hIso : (chartInc r s a b).isoOpensRange.hom ≫ U.2.isoSpec.hom = Spec.map eΓIso.hom :=
        openImmersion_isoOpensRange_isoSpec (chartInc r s a b) hAff hUle
      rw [Category.assoc, hIso, ← Spec.map_comp]
      congr 1
    have hVan := (hI A _ _ _ _ (Spec.map (CommRingCat.ofHom ψ) ≫ chartInc r s a b) h1 h2).mp ⟨hLift, hhLift⟩
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((h3 k).symm.trans (hVan k))

lemma mem_range_specMap_away {R : Type} [CommRing R] (g : R)
    (q : Spec (CommRingCat.of R)) (hg : g ∉ q.asIdeal) :
    q ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))) :=
  (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).symm ▸
    (show q ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) from hg)

/-- Affine open chart `chartInc r s a b : Spec (ℂ[Fin 5 ⊕ Fin 5]_{minor}) ⟶ Inc` properties:
open immersion, factorization through `chartW55`, covering of `Inc`, evaluation of bihomogeneous
polynomials, and Yoneda identification of `I.ideal` on each chart. -/
lemma chartInc_properties
    (F : MvPolynomial (Fin 6) ℂ) :
    let P5_std := (standardProjectiveO1 5).1
    let W55 := pullback P5_std.hom P5_std.hom
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := UopenP5.toScheme
    let openImmP5 : Inc ⟶ Prod := UopenP5.ι
    let cmp := standardProjectiveComparison 5
    have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
      have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
        IsPullback.isoPullback_hom_fst _
      have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]
        rfl
      exact h1.trans hProj.symm
    let cmpW55 : W55 ⟶ Prod :=
      pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
        (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
    letI : IsIso cmpW55 := cmpW55_isIso_aux
    let j : Inc ⟶ W55 := openImmP5 ≫ inv cmpW55
    let p₁ : Inc ⟶ P5_std.left := j ≫ pullback.fst P5_std.hom P5_std.hom
    let p₂ : Inc ⟶ P5_std.left := j ≫ pullback.snd P5_std.hom P5_std.hom
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    (∀ r s a b : Fin 6, IsOpenImmersion (chartInc r s a b)) ∧
    (∀ r s a b : Fin 6,
      chartInc r s a b ≫ openImmP5 =
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)
          (Localization.Away (chartMinor r s a b)))) ≫ chartW55 r s ≫ cmpW55) ∧
    (∀ r s a b : Fin 6,
      (chartInc r s a b).opensRange ≤
        p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓ p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) ∧
    (∀ x : Inc, ∃ r s a b : Fin 6, x ∈ (chartInc r s a b).opensRange) ∧
    (∀ (r s a b : Fin 6) (Q : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ)
      (hLe : ⊤ ≤ chartInc r s a b ⁻¹ᵁ (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓ p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s)),
      let R := Localization.Away (chartMinor r s a b)
      let Uchart : Inc.Opens := p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓ p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s
      let algInc : Algebra ℂ Γ(Inc, Uchart) :=
        ((Inc.presheaf.map (homOfLE le_top : Uchart ⟶ ⊤).op).hom.comp
          (((openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5).app ⊤).hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
      let evalQ : Γ(Inc, Uchart) :=
        letI := algInc
        MvPolynomial.aeval (Sum.elim
          (fun i => Inc.presheaf.map (homOfLE inf_le_left).op
            (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)))
          (fun k => Inc.presheaf.map (homOfLE inf_le_right).op
            (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k)))) Q
      (Scheme.ΓSpecIso (.of R)).hom ((chartInc r s a b).appLE Uchart ⊤ hLe evalQ) =
        algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s Q)) ∧
    (∀ (I : Inc.IdealSheafData),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      ∀ (r s a b : Fin 6) (hAff : IsAffineOpen (chartInc r s a b).opensRange),
        let R := Localization.Away (chartMinor r s a b)
        let eΓ : Γ(Inc, (chartInc r s a b).opensRange) →+* R :=
          ((chartInc r s a b).appLE (chartInc r s a b).opensRange ⊤ (fun q _ => ⟨q, rfl⟩) ≫
            (Scheme.ΓSpecIso (.of R)).hom).hom
        (I.ideal ⟨(chartInc r s a b).opensRange, hAff⟩).map eΓ =
          Ideal.span (Set.range (fun k : Fin 4 =>
            algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff k))))) := by
  intro P5_std W55 P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 cmp hcmp cmpW55 j p₁ p₂ coeff
  have hComp : ∀ r s a b : Fin 6,
      chartInc r s a b ≫ openImmP5 =
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)
          (Localization.Away (chartMinor r s a b)))) ≫ chartW55 r s ≫ cmpW55 :=
    fun r s a b => IsOpenImmersion.lift_fac _ _ _
  have hCompJ : ∀ r s a b : Fin 6,
      chartInc r s a b ≫ j =
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)
          (Localization.Away (chartMinor r s a b)))) ≫ chartW55 r s := fun r s a b => by
    dsimp only [j]
    rw [← Category.assoc, hComp r s a b, Category.assoc, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hOpen : ∀ r s a b : Fin 6, IsOpenImmersion (chartInc r s a b) := fun r s a b => inferInstance
  have hLe : ∀ r s a b : Fin 6,
      (chartInc r s a b).opensRange ≤
        p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓ p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s := by
    intro r s a b x hx
    obtain ⟨q, rfl⟩ := hx
    have hmem : j (chartInc r s a b q) ∈ (chartW55 r s).opensRange := by
      rw [← Scheme.Hom.comp_apply, hCompJ r s a b, Scheme.Hom.comp_apply]
      exact Set.mem_range_self _
    rw [(chartW55_properties r s).2.1] at hmem
    exact hmem
  have hCovers : ∀ x : Inc, ∃ r s a b : Fin 6, x ∈ (chartInc r s a b).opensRange := by
    intro x
    obtain ⟨r, hr⟩ := Opens.mem_iSup.mp ((ProjectiveSpace.iSup_U 5 ℂ).ge (Set.mem_univ (p₁ x)))
    obtain ⟨s, hs⟩ := Opens.mem_iSup.mp ((ProjectiveSpace.iSup_U 5 ℂ).ge (Set.mem_univ (p₂ x)))
    have hjx : j x ∈ (chartW55 r s).opensRange := by
      rw [(chartW55_properties r s).2.1]; exact ⟨hr, hs⟩
    obtain ⟨p, hp⟩ := hjx
    have hnotDiag : cmpW55 (chartW55 r s p) ∉ Set.range diagP5 := by
      rw [hp]
      have hxEq : cmpW55 (j x) = openImmP5 x := by
        dsimp only [j]; rw [← Scheme.Hom.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [hxEq]
      exact x.2
    rw [(chartW55_properties r s).2.2.2.2] at hnotDiag
    push_neg at hnotDiag
    obtain ⟨a, b, hab⟩ := hnotDiag
    have hpMem : p ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)
        (Localization.Away (chartMinor r s a b))))) :=
      mem_range_specMap_away (chartMinor r s a b) p hab
    obtain ⟨q, hq⟩ := hpMem
    refine ⟨r, s, a, b, q, ?_⟩
    apply openImmP5.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hComp r s a b, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hq, hp]
    dsimp only [j]
    rw [← Scheme.Hom.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ⟨hOpen, hComp, hLe, hCovers, fun r s a b Q hLe' => chartInc_evalQ r s a b Q hLe',
    chartInc_ideal_eq F⟩

/-- If a `d`-cycle `γ` on an integral `(d+1)`-dimensional scheme `W` locally of finite type over `ℂ`
is given on an affine open cover `{φ_ι : Spec R_ι ⟶ W}` by the divisor of a nonzero element `f_ι`
which is either a unit or generates a prime ideal, and all charts where `f_ι` is a non-unit contain
a common point `z₀` in `V(f_ι)`, then `γ = [x₀]_d` for a unique `x₀ ∈ pointsOfDimension W d`,
whose reduced closure `cycleComponent W x₀` is cut out on each non-unit chart by `Ideal.span {f_ι}`. -/
lemma openImmersion_vanishingIdeal_closure_singleton
    {X : Scheme.{0}} {R : Type} [CommRing R]
    (φ : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion φ]
    (hAff : IsAffineOpen φ.opensRange) (p : Spec (CommRingCat.of R))
    (hUle : ⊤ ≤ φ ⁻¹ᵁ φ.opensRange) :
    ((Scheme.IdealSheafData.vanishingIdeal ⟨closure {φ p}, isClosed_closure⟩).ideal
      ⟨φ.opensRange, hAff⟩).map
      ((φ.appLE φ.opensRange ⊤ hUle ≫ (Scheme.ΓSpecIso (.of R)).hom).hom) = p.asIdeal := by
  let U : X.affineOpens := ⟨φ.opensRange, hAff⟩
  haveI : IsIso (φ.appLE U.1 ⊤ hUle) := openImmersion_appLE_isIso φ hUle
  let eΓIso : Γ(X, U.1) ≅ CommRingCat.of R :=
    asIso (φ.appLE U.1 ⊤ hUle) ≪≫ Scheme.ΓSpecIso (.of R)
  have hIso : φ.isoOpensRange.hom ≫ U.2.isoSpec.hom = Spec.map eΓIso.hom :=
    openImmersion_isoOpensRange_isoSpec φ hAff hUle
  have hFrom : Spec.map eΓIso.hom ≫ U.2.fromSpec = φ := by
    rw [← hIso, Category.assoc]
    change φ.isoOpensRange.hom ≫ U.2.isoSpec.hom ≫ U.2.isoSpec.inv ≫ U.1.ι = φ
    rw [Iso.hom_inv_id_assoc, φ.isoOpensRange_hom_ι]
  haveI : IsOpenImmersion U.2.fromSpec := by unfold IsAffineOpen.fromSpec; infer_instance
  have hPrimeEq : U.2.primeIdealOf ⟨φ p, ⟨p, rfl⟩⟩ = Spec.map eΓIso.hom p := by
    apply U.2.fromSpec.isOpenEmbedding.injective
    rw [U.2.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, hFrom]
  rw [Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal (φ p) U ⟨p, rfl⟩, hPrimeEq]
  change (Ideal.comap eΓIso.hom.hom p.asIdeal).map eΓIso.hom.hom = p.asIdeal
  exact Ideal.map_comap_of_surjective eΓIso.hom.hom eΓIso.commRingCatIsoToRingEquiv.surjective p.asIdeal

end HodgeAtoms.IncidenceChowClass

end
