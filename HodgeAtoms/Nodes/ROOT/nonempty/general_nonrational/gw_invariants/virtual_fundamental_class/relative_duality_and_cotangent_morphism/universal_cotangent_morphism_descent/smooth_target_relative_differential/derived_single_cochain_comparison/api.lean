module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison

public noncomputable section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)

/-- The single-complex comparison without its identity factors. -/
theorem derivedSingleCochainComparison_eq_public (n : ℤ) (M : A) :
    derivedSingleCochainComparison F L α n M =
      α.app ((CochainComplex.singleFunctor A n).obj M) ≫
        DerivedCategory.Q.map
          ((singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M) := by
  have h1 : L.map ((DerivedCategory.singleFunctorIsoCompQ A n).hom.app M) = 𝟙 _ := L.map_id _
  have h2 : (DerivedCategory.singleFunctorIsoCompQ B n).inv.app (F.obj M) = 𝟙 _ := rfl
  unfold derivedSingleCochainComparison
  rw [h1, h2]
  erw [Category.id_comp, Category.comp_id]

/-- The single-complex comparison is natural in the object. -/
theorem derivedSingleCochainComparison_naturality_public (n : ℤ) {M N : A} (g : M ⟶ N) :
    L.map ((DerivedCategory.singleFunctor A n).map g) ≫
        derivedSingleCochainComparison F L α n N =
      derivedSingleCochainComparison F L α n M ≫
        (DerivedCategory.singleFunctor B n).map (F.map g) := by
  rw [derivedSingleCochainComparison_eq_public, derivedSingleCochainComparison_eq_public]
  have h1 := α.naturality ((CochainComplex.singleFunctor A n).map g)
  have h2 := (singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.naturality g
  change L.map (DerivedCategory.Q.map ((CochainComplex.singleFunctor A n).map g)) ≫ _ =
    _ ≫ DerivedCategory.Q.map ((CochainComplex.singleFunctor B n).map (F.map g))
  have h1' : L.map (DerivedCategory.Q.map ((CochainComplex.singleFunctor A n).map g)) ≫
      α.app ((CochainComplex.singleFunctor A n).obj N) =
      α.app ((CochainComplex.singleFunctor A n).obj M) ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((CochainComplex.singleFunctor A n).map g)) := h1
  rw [← Category.assoc, h1', Category.assoc, Category.assoc, ← Functor.map_comp]
  erw [← Functor.map_comp]
  exact congrArg (fun z => α.app ((CochainComplex.singleFunctor A n).obj M) ≫
    DerivedCategory.Q.map z) h2

variable {K₁ : CochainComplex A ℤ} {K₂ : CochainComplex B ℤ} {Ω₁ : A} {Ω₂ : B}
  (aug₁ : K₁ ⟶ (CochainComplex.singleFunctor A 0).obj Ω₁)
  (aug₂ : K₂ ⟶ (CochainComplex.singleFunctor B 0).obj Ω₂)
  (n : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁ ⟶ K₂) (l : F.obj Ω₁ ⟶ Ω₂)

/-- A square of augmentations on cochains gives the matching square after the
comparison with the derived functor. -/
@[blueprint "derived_single_cochain_comparison_augmentation"]
theorem derivedSingleCochainComparison_augmentation
    (h : n ≫ aug₂ = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map aug₁ ≫
      (F.mapCochainComplexSingleFunctor 0).hom.app Ω₁ ≫
        (CochainComplex.singleFunctor B 0).map l) :
    L.map (DerivedCategory.Q.map aug₁) ≫ derivedSingleCochainComparison F L α 0 Ω₁ ≫
        (DerivedCategory.singleFunctor B 0).map l =
      (α.app K₁ ≫ DerivedCategory.Q.map n) ≫ DerivedCategory.Q.map aug₂ := by
  have h1 : L.map (DerivedCategory.Q.map aug₁) ≫
      α.app ((CochainComplex.singleFunctor A 0).obj Ω₁) =
      α.app K₁ ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map aug₁) :=
    α.naturality aug₁
  rw [derivedSingleCochainComparison_eq_public]
  calc _ = (L.map (DerivedCategory.Q.map aug₁) ≫
          α.app ((CochainComplex.singleFunctor A 0).obj Ω₁)) ≫
          DerivedCategory.Q.map ((singleMapHomologicalComplex F
            (ComplexShape.up ℤ) 0).hom.app Ω₁) ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor B 0).map l) := by
        simp only [Category.assoc]; rfl
    _ = (α.app K₁ ≫
            DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map aug₁)) ≫
          DerivedCategory.Q.map ((singleMapHomologicalComplex F
            (ComplexShape.up ℤ) 0).hom.app Ω₁) ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor B 0).map l) :=
        congrArg (· ≫ _) h1
    _ = α.app K₁ ≫ DerivedCategory.Q.map (n ≫ aug₂) := by
        rw [h, Functor.map_comp, Functor.map_comp, Category.assoc]; rfl
    _ = _ := by rw [Functor.map_comp, Category.assoc]

/-- On degree-zero homology, a map from `K₁` to its zeroth homology placed in
degree zero, followed by the comparison and the induced maps, agrees with the
cochain-level comparison followed by the augmentation of `K₂`. -/
theorem derivedSingleCochainComparison_augmentation_homology
    (h : n ≫ aug₂ = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map aug₁ ≫
      (F.mapCochainComplexSingleFunctor 0).hom.app Ω₁ ≫
        (CochainComplex.singleFunctor B 0).map l)
    (q : DerivedCategory.Q.obj K₁ ⟶ (DerivedCategory.singleFunctor A 0).obj
      ((DerivedCategory.homologyFunctor A 0).obj (DerivedCategory.Q.obj K₁)))
    (hq : (DerivedCategory.homologyFunctor A 0).map q ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).hom.app _ = 𝟙 _)
    (inj : Function.Injective (fun f : DerivedCategory.Q.obj K₁ ⟶
        (DerivedCategory.singleFunctor A 0).obj Ω₁ =>
      (DerivedCategory.homologyFunctor A 0).map f ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).hom.app Ω₁)) :
    ((DerivedCategory.homologyFunctor B 0).map
          (L.map q ≫ derivedSingleCochainComparison F L α 0 _) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso B 0).hom.app _) ≫
      F.map ((DerivedCategory.homologyFunctor A 0).map (DerivedCategory.Q.map aug₁) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).hom.app Ω₁) ≫ l =
    (DerivedCategory.homologyFunctor B 0).map (α.app K₁ ≫ DerivedCategory.Q.map n) ≫
      (DerivedCategory.homologyFunctor B 0).map (DerivedCategory.Q.map aug₂) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso B 0).hom.app Ω₂ := by
  set γ : (DerivedCategory.homologyFunctor A 0).obj (DerivedCategory.Q.obj K₁) ⟶ Ω₁ :=
    (DerivedCategory.homologyFunctor A 0).map (DerivedCategory.Q.map aug₁) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).hom.app Ω₁ with hγ
  let sA := (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).hom
  let sB := (DerivedCategory.singleFunctorCompHomologyFunctorIso B 0).hom
  have hqγ : q ≫ (DerivedCategory.singleFunctor A 0).map γ = DerivedCategory.Q.map aug₁ := by
    apply inj
    have nat : (DerivedCategory.homologyFunctor A 0).map
          ((DerivedCategory.singleFunctor A 0).map γ) ≫ sA.app Ω₁ = sA.app _ ≫ γ :=
      sA.naturality γ
    change (DerivedCategory.homologyFunctor A 0).map (q ≫ _) ≫ sA.app Ω₁ = γ
    rw [Functor.map_comp, Category.assoc, nat, ← Category.assoc, hq, Category.id_comp]
  have natB : (DerivedCategory.homologyFunctor B 0).map
      ((DerivedCategory.singleFunctor B 0).map (F.map γ ≫ l)) ≫ sB.app Ω₂ =
      sB.app _ ≫ F.map γ ≫ l := sB.naturality (F.map γ ≫ l)
  have key : (L.map q ≫ derivedSingleCochainComparison F L α 0 _) ≫
        (DerivedCategory.singleFunctor B 0).map (F.map γ ≫ l) =
      (α.app K₁ ≫ DerivedCategory.Q.map n) ≫ DerivedCategory.Q.map aug₂ := by
    rw [← derivedSingleCochainComparison_augmentation F L α aug₁ aug₂ n l h, ← hqγ,
      L.map_comp, Functor.map_comp]
    have e := derivedSingleCochainComparison_naturality_public F L α 0 γ
    calc _ = L.map q ≫ (derivedSingleCochainComparison F L α 0 _ ≫
              (DerivedCategory.singleFunctor B 0).map (F.map γ)) ≫
            (DerivedCategory.singleFunctor B 0).map l := by simp only [Category.assoc]
      _ = _ := by rw [← e]; simp only [Category.assoc]
  calc _ = (DerivedCategory.homologyFunctor B 0).map
              (L.map q ≫ derivedSingleCochainComparison F L α 0 _) ≫
            (sB.app _ ≫ F.map γ ≫ l) := Category.assoc _ _ _
    _ = (DerivedCategory.homologyFunctor B 0).map
          ((L.map q ≫ derivedSingleCochainComparison F L α 0 _) ≫
            (DerivedCategory.singleFunctor B 0).map (F.map γ ≫ l)) ≫ sB.app Ω₂ := by
        rw [← natB, Functor.map_comp _ (L.map q ≫ derivedSingleCochainComparison F L α 0 _),
          Category.assoc]
    _ = (DerivedCategory.homologyFunctor B 0).map ((α.app K₁ ≫ DerivedCategory.Q.map n) ≫
            DerivedCategory.Q.map aug₂) ≫ sB.app Ω₂ := by rw [key]
    _ = _ := by
        rw [Functor.map_comp _ (α.app K₁ ≫ DerivedCategory.Q.map n), Category.assoc]

end HodgeAtoms
