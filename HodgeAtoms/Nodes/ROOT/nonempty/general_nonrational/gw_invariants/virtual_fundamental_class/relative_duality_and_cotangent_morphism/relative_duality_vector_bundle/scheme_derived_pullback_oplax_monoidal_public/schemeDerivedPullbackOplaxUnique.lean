module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import HodgeAtoms.Nodes.def.SchemeModulePullbackDerivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option cleanup.letToHave false in
/-- Any two oplax-monoidal structures on total left-derived scheme-module pullback satisfying
the flat-term K-flat resolution compatibility conditions of `schemeDerivedPullbackOplaxMonoidal`
are equal. -/
@[blueprint "scheme_derived_pullback_oplax_unique"]
theorem schemeDerivedPullbackOplaxUnique {X Y : Scheme.{u}} (f : X ⟶ Y) :
    let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
    let F : AY ⥤ AX := Scheme.Modules.pullback f
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
    letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
    let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
    letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
    letI : MonoidalCategory (CochainComplex AY ℤ) := (SchemeFlatCochain.sourceData Y.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) := (SchemeFlatCochain.sourceData X.sheaf).monoidal
    let CY := (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
    let CX := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
    letI : CY.IsMonoidal := flat_kflat_monoidal_closure Y.sheaf
    letI : CX.IsMonoidal := flat_kflat_monoidal_closure X.sheaf
    let QY : CY.FullSubcategory ⥤ DerivedCategory AY := (SchemeFlatCochain.localizationData Y.sheaf).functor
    let QX : CX.FullSubcategory ⥤ DerivedCategory AX := (SchemeFlatCochain.localizationData X.sheaf).functor
    letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal Y.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal X.sheaf
    let Spec (m : L.OplaxMonoidal) : Prop :=
      ∃ (h : ∀ K : CY.FullSubcategory, CX (P.obj K.obj)),
        let G := CX.lift (CY.ι ⋙ P) h
        ∃ g : G.OplaxMonoidal,
          letI := g
          letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal f
          letI := m
          let c := fun K : CY.FullSubcategory =>
            L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
              a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
          (∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
            F.map (ιTensorObj K.obj M.obj p q n hpq) ≫
                (Functor.OplaxMonoidal.δ G K M).hom.f n =
              Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
                ιTensorObj (G.obj K).obj (G.obj M).obj p q n hpq) ∧
          ((Functor.OplaxMonoidal.η G).hom.f 0 ≫
              (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AX)).hom =
            F.map
                (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AY)).hom ≫
              Functor.OplaxMonoidal.η F) ∧
          (∀ K : CY.FullSubcategory, IsIso (c K)) ∧
          (∀ K M : CY.FullSubcategory,
            Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫ (c K ⊗ₘ c M) =
              c (K ⊗ M) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) K M) ∧
          (Functor.OplaxMonoidal.η (QY ⋙ L) =
            c (𝟙_ CY.FullSubcategory) ≫ Functor.OplaxMonoidal.η (G ⋙ QX))
    ∀ m₁ m₂ : L.OplaxMonoidal, Spec m₁ → Spec m₂ → m₁ = m₂ := by
  intro AY AX F P W L a CY CX QY QX Spec m₁ m₂ hm₁ hm₂
  let _ : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  let _ : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
  let _ : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
  let _ : MonoidalCategory (CochainComplex AY ℤ) := (SchemeFlatCochain.sourceData Y.sheaf).monoidal
  let _ : MonoidalCategory (CochainComplex AX ℤ) := (SchemeFlatCochain.sourceData X.sheaf).monoidal
  let _ : CY.IsMonoidal := flat_kflat_monoidal_closure Y.sheaf
  let _ : CX.IsMonoidal := flat_kflat_monoidal_closure X.sheaf
  let _ : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal Y.sheaf
  let _ : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal X.sheaf
  rcases hm₁ with ⟨h₁, g₁, hδ₁, hη₁, hc, hLδ₁, hLη₁⟩
  rcases hm₂ with ⟨h₂, g₂, hδ₂, hη₂, _, hLδ₂, hLη₂⟩
  have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
  subst hh
  let G := CX.lift (CY.ι ⋙ P) h₁
  have hg : g₁ = g₂ := by
    apply Functor.OplaxMonoidal.ext
    · apply InducedCategory.hom_ext
      apply HomologicalComplex.hom_ext
      intro n
      by_cases hn : n = 0
      · subst hn
        have h0 := hη₁.trans hη₂.symm
        exact (cancel_mono (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AX)).hom).mp h0
      · have hz : Limits.IsZero (((HomologicalComplex.single AX (ComplexShape.up ℤ) 0).obj
            (𝟙_ AX)).X n) :=
          HomologicalComplex.isZero_single_obj_X (V := AX) (c := ComplexShape.up ℤ) 0 (𝟙_ AX) n hn
        exact hz.eq_of_tgt _ _
    · funext K M
      apply InducedCategory.hom_ext
      apply HomologicalComplex.hom_ext
      intro n
      let adj := Scheme.Modules.pullbackPushforwardAdjunction f
      apply (adj.homEquiv _ _).injective
      apply GradedObject.Monoidal.tensorObj_ext
      intro p q hpq
      have h1 := adj.homEquiv_naturality_left (ιTensorObj K.obj M.obj p q n hpq)
        ((@Functor.OplaxMonoidal.δ _ _ _ _ _ _ G g₁ K M).hom.f n)
      have h2 := adj.homEquiv_naturality_left (ιTensorObj K.obj M.obj p q n hpq)
        ((@Functor.OplaxMonoidal.δ _ _ _ _ _ _ G g₂ K M).hom.f n)
      exact h1.symm.trans ((congrArg (adj.homEquiv _ _)
        ((hδ₁ K M p q n hpq).trans (hδ₂ K M p q n hpq).symm)).trans h2)
  subst hg
  have hη : @Functor.OplaxMonoidal.η _ _ _ _ _ _ L m₁ =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ L m₂ := by
    have hcomp := hLη₁.trans hLη₂.symm
    change L.map (Functor.OplaxMonoidal.η QY) ≫ @Functor.OplaxMonoidal.η _ _ _ _ _ _ L m₁ =
      L.map (Functor.OplaxMonoidal.η QY) ≫ @Functor.OplaxMonoidal.η _ _ _ _ _ _ L m₂ at hcomp
    exact (cancel_epi (L.map (Functor.OplaxMonoidal.η QY))).mp hcomp
  have hδ_on : ∀ K M : CY.FullSubcategory,
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₁ (QY.obj K) (QY.obj M) =
        @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₂ (QY.obj K) (QY.obj M) := by
    intro K M
    have _ : IsIso (L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)) := hc K
    have _ : IsIso (L.map ((DerivedCategory.quotientCompQhIso AY).hom.app M.obj) ≫
        a.app M.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj M.obj)) := hc M
    have h1 := (cancel_mono _).mp ((hLδ₁ K M).trans (hLδ₂ K M).symm)
    change L.map (Functor.OplaxMonoidal.δ QY K M) ≫
        @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₁ (QY.obj K) (QY.obj M) =
      L.map (Functor.OplaxMonoidal.δ QY K M) ≫
        @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₂ (QY.obj K) (QY.obj M) at h1
    exact (cancel_epi (L.map (Functor.OplaxMonoidal.δ QY K M))).mp h1
  have hδ : @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₁ =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₂ := by
    have _ : QY.IsLocalization (SchemeFlatCochain.localizationData Y.sheaf).weakEquivalences :=
      (SchemeFlatCochain.localizationData Y.sheaf).isLocalization
    have _ : QY.EssSurj :=
      Localization.essSurj QY (SchemeFlatCochain.localizationData Y.sheaf).weakEquivalences
    funext A B
    let eA := QY.objObjPreimageIso A
    let eB := QY.objObjPreimageIso B
    have hnat₁ : L.map (eA.hom ⊗ₘ eB.hom) ≫ @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₁ A B =
        @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₁ (QY.obj (QY.objPreimage A))
          (QY.obj (QY.objPreimage B)) ≫ (L.map eA.hom ⊗ₘ L.map eB.hom) := by
      let _ := m₁
      exact (Functor.OplaxMonoidal.δ_natural L eA.hom eB.hom).symm
    have hnat₂ : L.map (eA.hom ⊗ₘ eB.hom) ≫ @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₂ A B =
        @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₂ (QY.obj (QY.objPreimage A))
          (QY.obj (QY.objPreimage B)) ≫ (L.map eA.hom ⊗ₘ L.map eB.hom) := by
      let _ := m₂
      exact (Functor.OplaxMonoidal.δ_natural L eA.hom eB.hom).symm
    have hcomp : L.map (eA.hom ⊗ₘ eB.hom) ≫ @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₁ A B =
        L.map (eA.hom ⊗ₘ eB.hom) ≫ @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L m₂ A B := by
      rw [hnat₁, hnat₂, hδ_on]
    exact (cancel_epi (L.map (eA.hom ⊗ₘ eB.hom))).mp hcomp
  exact Functor.OplaxMonoidal.ext hη hδ

end HodgeAtoms
