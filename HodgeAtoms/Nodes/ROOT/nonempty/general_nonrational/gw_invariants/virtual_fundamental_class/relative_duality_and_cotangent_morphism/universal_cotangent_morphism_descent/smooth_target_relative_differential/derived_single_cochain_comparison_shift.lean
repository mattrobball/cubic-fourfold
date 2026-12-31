module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
import StacksFrontier.Homology.DerivedIndexing.SingleDegreeShift

public noncomputable section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]

private theorem comp_eq_of_comp_inv_eq {C : Type*} [Category* C] {x y y' z z' : C}
    (f : x ⟶ y) (e : y ≅ y') (c : x ≅ z) (s : z ≅ z') (t : z' ⟶ y')
    (h : t ≫ e.inv = s.inv ≫ c.inv ≫ f) : f ≫ e.hom = c.hom ≫ s.hom ≫ t := by
  have h' : t = (s.inv ≫ c.inv ≫ f) ≫ e.hom := by rw [← h, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  simp [h']

private theorem comp_shift_paste {C : Type*} [Category* C]
    {x₀ x₁ x₂ x₃ x₄ y₂ y₃ y₄ z₁ z₂ z₃ : C}
    (l : x₀ ⟶ x₁) (lt : x₁ ⟶ x₂) (αn : x₂ ⟶ x₃) (en : x₃ ⟶ x₄) (αa : x₁ ⟶ y₂) (qf : y₂ ⟶ x₃)
    (cf : y₂ ⟶ y₃) (ea : y₃ ⟶ y₄) (tb : y₄ ⟶ x₄) (s : x₀ ⟶ z₁) (αK : z₁ ⟶ z₂) (q : y₃ ≅ z₂)
    (eq : z₂ ⟶ z₃) (q' : y₄ ≅ z₃) (h₁ : lt ≫ αn = αa ≫ qf) (h₂ : qf ≫ en = cf ≫ ea ≫ tb)
    (h₃ : s ≫ αK = l ≫ αa ≫ cf ≫ q.hom) (h₄ : ea ≫ q'.hom = q.hom ≫ eq) :
    (l ≫ lt) ≫ αn ≫ en = s ≫ (αK ≫ eq) ≫ q'.inv ≫ tb := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃, ← reassoc_of% h₄, Iso.hom_inv_id_assoc]

/-- The comparison of single complexes with their image under an additive functor commutes with
the shift identifications of single complexes. -/
theorem map_shiftIso_comp_singleMapHomologicalComplex (a n n' : ℤ) (h : a + n = n') (M : A) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (((CochainComplex.singleFunctors A).shiftIso a n n' h).hom.app M) ≫
        (singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app
          ((CochainComplex.singleFunctor A n').obj M) ≫
        ((singleMapHomologicalComplex F (ComplexShape.up ℤ) n').hom.app M)⟦a⟧' ≫
          ((CochainComplex.singleFunctors B).shiftIso a n n' h).hom.app (F.obj M) := by
  exact comp_eq_of_comp_inv_eq _ ((singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app M)
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).app
      ((CochainComplex.singleFunctor A n').obj M))
    ((shiftFunctor (CochainComplex B ℤ) a).mapIso
      ((singleMapHomologicalComplex F (ComplexShape.up ℤ) n').app M)) _
    (Stacks.DerivedIndexing.singleMapHomologicalComplex_shiftIso F a n n' h M)

/-- The single-complex comparison commutes with the shift identifications of single complexes,
for every shift comparison of the derived functor that is compatible with the cochain
comparison. -/
theorem derivedSingleCochainComparison_shift
    (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) (a : ℤ)
    (σ : shiftFunctor (DerivedCategory A) a ⋙ L ⟶ L ⋙ shiftFunctor (DerivedCategory B) a)
    (hσ : ∀ K : CochainComplex A ℤ, σ.app (DerivedCategory.Q.obj K) ≫ (α.app K)⟦a⟧' =
      L.map ((DerivedCategory.Q.commShiftIso a).inv.app K) ≫ α.app (K⟦a⟧) ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).commShiftIso a).hom.app
          K)
    (n n' : ℤ) (h : a + n = n') (M : A) :
    L.map (((DerivedCategory.singleFunctors A).shiftIso a n n' h).hom.app M) ≫
        derivedSingleCochainComparison F L α n M =
      σ.app ((DerivedCategory.singleFunctor A n').obj M) ≫
        (derivedSingleCochainComparison F L α n' M)⟦a⟧' ≫
          ((DerivedCategory.singleFunctors B).shiftIso a n n' h).hom.app (F.obj M) := by
  have hA : ((DerivedCategory.singleFunctors A).shiftIso a n n' h).hom.app M =
      (DerivedCategory.Q.commShiftIso a).inv.app ((CochainComplex.singleFunctor A n').obj M) ≫
        DerivedCategory.Q.map (((CochainComplex.singleFunctors A).shiftIso a n n' h).hom.app M) := by
    simp [DerivedCategory.singleFunctors, SingleFunctors.postcomp]
  have hB : ((DerivedCategory.singleFunctors B).shiftIso a n n' h).hom.app (F.obj M) =
      (DerivedCategory.Q.commShiftIso a).inv.app
          ((CochainComplex.singleFunctor B n').obj (F.obj M)) ≫
        DerivedCategory.Q.map
          (((CochainComplex.singleFunctors B).shiftIso a n n' h).hom.app (F.obj M)) := by
    simp [DerivedCategory.singleFunctors, SingleFunctors.postcomp]
  have hα := α.naturality (((CochainComplex.singleFunctors A).shiftIso a n n' h).hom.app M)
  dsimp only [Functor.comp_map] at hα
  have hQ := (DerivedCategory.Q.commShiftIso a).hom.naturality
    ((singleMapHomologicalComplex F (ComplexShape.up ℤ) n').hom.app M)
  dsimp only [Functor.comp_map] at hQ
  have hs := hσ ((CochainComplex.singleFunctor A n').obj M)
  have hc := map_shiftIso_comp_singleMapHomologicalComplex F a n n' h M
  have hc' := congrArg DerivedCategory.Q.map hc
  simp only [Functor.map_comp] at hc'
  rw [Functor.commShiftIso_comp_hom_app] at hs
  rw [hA, hB, derivedSingleCochainComparison_eq_public, derivedSingleCochainComparison_eq_public,
    Functor.map_comp, Functor.map_comp]
  exact comp_shift_paste _ _ _ _ _ _ _ _ _ _ _
    ((DerivedCategory.Q.commShiftIso a).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor A n').obj M))) _
    ((DerivedCategory.Q.commShiftIso a).app ((CochainComplex.singleFunctor B n').obj (F.obj M)))
    hα hc' hs hQ

end HodgeAtoms
