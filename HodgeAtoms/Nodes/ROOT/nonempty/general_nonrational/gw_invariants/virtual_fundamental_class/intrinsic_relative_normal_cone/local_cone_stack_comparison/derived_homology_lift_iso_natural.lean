module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- For an exact functor `F : 𝒜 ⥤ ℬ` identified with a functor `D : D(𝒜) ⥤ D(ℬ)`
via a natural isomorphism `lift : F.mapDerivedCategory ⟶ D`, the induced degree-zero
homology comparison `H⁰(D(Q(M))) ≅ F(H⁰(Q(M)))` is natural with respect to all
derived-category morphisms `Q(M₁) ⟶ Q(M₂)`. -/
@[blueprint "derived_homology_lift_iso_natural"]
theorem derivedHomologyLiftIso_natural
    {𝒜 ℬ : Type (u + 2)} [Category.{u + 1} 𝒜] [Category.{u + 1} ℬ]
    [Abelian 𝒜] [Abelian ℬ]
    [HasDerivedCategory.{u + 1} 𝒜] [HasDerivedCategory.{u + 1} ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (D : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ)
    (lift : F.mapDerivedCategory ⟶ D) [IsIso lift]
    (θRaw : ∀ M : CochainComplex 𝒜 ℤ,
      (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj (DerivedCategory.Q.obj M)) ≅
        F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj (DerivedCategory.Q.obj M)))
    (hθRaw_eq : ∀ M : CochainComplex 𝒜 ℤ,
      (θRaw M).hom =
        (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj M))) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app M) ≫
          (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          ((M.sc 0).mapHomologyIso F).hom ≫
          F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).inv.app M))
    {M₁ M₂ : CochainComplex 𝒜 ℤ} (g : DerivedCategory.Q.obj M₁ ⟶ DerivedCategory.Q.obj M₂) :
    (DerivedCategory.homologyFunctor ℬ 0).map (D.map g) ≫ (θRaw M₂).hom =
      (θRaw M₁).hom ≫ F.map ((DerivedCategory.homologyFunctor 𝒜 0).map g) := by
  have hCochain : ∀ {M₁ M₂ : CochainComplex 𝒜 ℤ} (f : M₁ ⟶ M₂),
      (DerivedCategory.homologyFunctor ℬ 0).map (D.map (DerivedCategory.Q.map f)) ≫
          (θRaw M₂).hom =
        (θRaw M₁).hom ≫ F.map ((DerivedCategory.homologyFunctor 𝒜 0).map
          (DerivedCategory.Q.map f)) := by
    intro M₁ M₂ f
    rw [hθRaw_eq M₁, hθRaw_eq M₂]
    have hLiftNat :
        D.map (DerivedCategory.Q.map f) ≫ inv (lift.app (DerivedCategory.Q.obj M₂)) =
          inv (lift.app (DerivedCategory.Q.obj M₁)) ≫
            F.mapDerivedCategory.map (DerivedCategory.Q.map f) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (lift.naturality (DerivedCategory.Q.map f)).symm
    have h1 :
        (DerivedCategory.homologyFunctor ℬ 0).map (D.map (DerivedCategory.Q.map f)) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj M₂))) =
        (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj M₁))) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map
            (F.mapDerivedCategory.map (DerivedCategory.Q.map f)) := by
      rw [← Functor.map_comp, hLiftNat, Functor.map_comp]
    have h2 :
        (DerivedCategory.homologyFunctor ℬ 0).map
            (F.mapDerivedCategory.map (DerivedCategory.Q.map f)) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app M₂) =
        (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app M₁) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map
            (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, F.mapDerivedCategoryFactors_hom_naturality f]
    have h3 := DerivedCategory.homologyFunctorFactors_hom_naturality
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0
    have h4 :
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0 ≫
          ((M₂.sc 0).mapHomologyIso F).hom =
        ((M₁.sc 0).mapHomologyIso F).hom ≫ F.map (HomologicalComplex.homologyMap f 0) :=
      ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor 𝒜 (ComplexShape.up ℤ) 0).map f) F
    have h5 :
        F.map (HomologicalComplex.homologyMap f 0) ≫
          F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).inv.app M₂) =
        F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).inv.app M₁) ≫
          F.map ((DerivedCategory.homologyFunctor 𝒜 0).map (DerivedCategory.Q.map f)) := by
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).inv.naturality f)
    rw [← Category.assoc, h1, Category.assoc]
    rw [← Category.assoc ((DerivedCategory.homologyFunctor ℬ 0).map
      (F.mapDerivedCategory.map (DerivedCategory.Q.map f))), h2, Category.assoc]
    rw [← Category.assoc ((DerivedCategory.homologyFunctor ℬ 0).map
      (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f))), h3,
      Category.assoc]
    rw [← Category.assoc (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0), h4, Category.assoc]
    rw [h5]
    simp only [Category.assoc]
  let W := HomotopyCategory.quasiIso 𝒜 (ComplexShape.up ℤ)
  have : W.HasRightCalculusOfFractions := by
    dsimp only [W]
    rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    infer_instance
  let gH : DerivedCategory.Qh.obj ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj M₁) ⟶
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj M₂) :=
    (DerivedCategory.quotientCompQhIso 𝒜).hom.app M₁ ≫ g ≫
      (DerivedCategory.quotientCompQhIso 𝒜).inv.app M₂
  obtain ⟨rf, hrf⟩ := Localization.exists_rightFraction (L := DerivedCategory.Qh) (W := W) gH
  obtain ⟨s_ch, hs_ch⟩ := (HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).map_surjective rf.s
  obtain ⟨f_ch, hf_ch⟩ := (HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).map_surjective rf.f
  have hs_qi : QuasiIso s_ch :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff s_ch).1 (by rw [hs_ch]; exact rf.hs)
  have : IsIso (DerivedCategory.Q.map s_ch) :=
    Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)) s_ch hs_qi
  have hsq : DerivedCategory.Q.map s_ch ≫ g = DerivedCategory.Q.map f_ch := by
    have hrf' : DerivedCategory.Qh.map rf.s ≫ gH = DerivedCategory.Qh.map rf.f := by
      rw [hrf]
      dsimp only [MorphismProperty.RightFraction.map]
      simp
    have hsQ := (DerivedCategory.quotientCompQhIso 𝒜).inv.naturality s_ch
    have hfQ := (DerivedCategory.quotientCompQhIso 𝒜).inv.naturality f_ch
    simp only [Functor.comp_map] at hsQ hfQ
    rw [hs_ch] at hsQ
    rw [hf_ch] at hfQ
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso 𝒜).inv.app M₂)).mp
    calc
      (DerivedCategory.Q.map s_ch ≫ g) ≫ (DerivedCategory.quotientCompQhIso 𝒜).inv.app M₂
        = DerivedCategory.Q.map s_ch ≫ (DerivedCategory.quotientCompQhIso 𝒜).inv.app M₁ ≫
            gH := by simp only [gH, Category.assoc, Iso.inv_hom_id_app_assoc]
      _ = (DerivedCategory.quotientCompQhIso 𝒜).inv.app rf.X'.as ≫
            DerivedCategory.Qh.map rf.s ≫ gH := by
          rw [← Category.assoc, hsQ, Category.assoc]
      _ = (DerivedCategory.quotientCompQhIso 𝒜).inv.app rf.X'.as ≫
            DerivedCategory.Qh.map rf.f := by rw [hrf']
      _ = DerivedCategory.Q.map f_ch ≫ (DerivedCategory.quotientCompQhIso 𝒜).inv.app M₂ :=
          hfQ.symm
  apply (cancel_epi ((DerivedCategory.homologyFunctor ℬ 0).map
    (D.map (DerivedCategory.Q.map s_ch)))).mp
  calc
    (DerivedCategory.homologyFunctor ℬ 0).map (D.map (DerivedCategory.Q.map s_ch)) ≫
        (DerivedCategory.homologyFunctor ℬ 0).map (D.map g) ≫ (θRaw M₂).hom
      = (DerivedCategory.homologyFunctor ℬ 0).map (D.map (DerivedCategory.Q.map f_ch)) ≫
          (θRaw M₂).hom := by
        rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hsq]
    _ = (θRaw rf.X'.as).hom ≫
          F.map ((DerivedCategory.homologyFunctor 𝒜 0).map (DerivedCategory.Q.map f_ch)) :=
        hCochain f_ch
    _ = (θRaw rf.X'.as).hom ≫
          F.map ((DerivedCategory.homologyFunctor 𝒜 0).map (DerivedCategory.Q.map s_ch)) ≫
          F.map ((DerivedCategory.homologyFunctor 𝒜 0).map g) := by
        rw [← hsq, Functor.map_comp, Functor.map_comp]
    _ = (DerivedCategory.homologyFunctor ℬ 0).map (D.map (DerivedCategory.Q.map s_ch)) ≫
          (θRaw M₁).hom ≫ F.map ((DerivedCategory.homologyFunctor 𝒜 0).map g) := by
        rw [← Category.assoc, ← hCochain s_ch, Category.assoc]

end HodgeAtoms.Stack
