module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import HodgeConjecture.Mathlib.Algebra.Homology.HomComplexSingle
public import StacksFrontier.Homology.HomComplex.HomologyFunctoriality
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.RightDerivedSheafToPresheaf
public import StacksFrontier.Homology.HomComplex.RHom
public import Other.Algebra.Homology.HomComplexPostcompNaturality
public import HodgeConjecture.Mathlib.Algebra.Homology.HomComplexPrecomp
public import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms

/-- Transport of a HomComplex class through pre/postcomposition, fromSingle and a
Coyoneda-to-Γ identification compatible with `ι`, equals the Γ-image under `t'`. -/
theorem alphaIdentity {C : Type*} [Category C] [Abelian C]
    {X X' : C} (ι : X ⟶ X') {S T : CochainComplex C ℤ} (t' : S ⟶ T)
    (Γ : C ⥤ AddCommGrpCat.{0}) [Γ.Additive]
    (ηX : CategoryTheory.preadditiveCoyoneda.obj (Opposite.op X) ≅ Γ)
    (ηX' : CategoryTheory.preadditiveCoyoneda.obj (Opposite.op X') ≅ Γ)
    (hη : ∀ (F : C) (φ : X' ⟶ F), ηX.hom.app F (ι ≫ φ) = ηX'.hom.app F φ)
    (z : CochainComplex.HomComplex.Cocycle ((CochainComplex.singleFunctor C 0).obj X') S 2) :
    ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) ((2 : ℕ) : ℤ)).mapIso
        (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X T ≪≫
          (NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app T)).addCommGroupIsoToAddEquiv
      ((CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor C 0).obj X) T ((2 : ℕ) : ℤ)).symm
        (Stacks.cohomologyClassPrecomp
            ((CochainComplex.singleFunctor C 0).map ι) T ((2 : ℕ) : ℤ)
            (Stacks.cohomologyClassPostcomp
              ((CochainComplex.singleFunctor C 0).obj X') t' ((2 : ℕ) : ℤ)
              (CochainComplex.HomComplex.CohomologyClass.mk z))))
      = HomologicalComplex.homologyMap
          ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t') ((2 : ℕ) : ℤ)
          (((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ)
              ((2 : ℕ) : ℤ)).mapIso
            (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X' S ≪≫
              (NatIso.mapHomologicalComplex ηX' (ComplexShape.up ℤ)).app S)).addCommGroupIsoToAddEquiv
            ((CochainComplex.HomComplex.homologyAddEquiv
                ((CochainComplex.singleFunctor C 0).obj X') S ((2 : ℕ) : ℤ)).symm
              (CochainComplex.HomComplex.CohomologyClass.mk z))) := by
  have homComplexPostcomp_eq_postcompMap (K : CochainComplex C ℤ)
      {L M : CochainComplex C ℤ} (g : L ⟶ M) :
      Stacks.homComplexPostcomp K g = CochainComplex.HomComplex.postcompMap K g := by
    ext n z; rfl
  have homComplexPrecomp_eq_precompMap {K K' : CochainComplex C ℤ}
      (f : K' ⟶ K) (L : CochainComplex C ℤ) :
      Stacks.homComplexPrecomp f L = CochainComplex.HomComplex.precompMap f L := by
    ext n z; rfl
  have alphaIdentity_chain :
      CochainComplex.HomComplex.precompMap ((CochainComplex.singleFunctor C 0).map ι) S ≫
        CochainComplex.HomComplex.postcompMap
          ((CochainComplex.singleFunctor C 0).obj X) t' ≫
        (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X T ≪≫
          (NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app T).hom =
      (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X' S ≪≫
          (NatIso.mapHomologicalComplex ηX' (ComplexShape.up ℤ)).app S).hom ≫
        (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t' := by
    have hηmap : (NatTrans.mapHomologicalComplex (CategoryTheory.preadditiveCoyoneda.map ι.op)
          (ComplexShape.up ℤ)).app S ≫
          ((NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app S).hom =
        ((NatIso.mapHomologicalComplex ηX' (ComplexShape.up ℤ)).app S).hom := by
      ext n φ
      simp only [HomologicalComplex.comp_f, AddCommGrpCat.comp_apply]
      exact hη (S.X n) φ
    have hηnat :
        ((CategoryTheory.preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map t' ≫
          ((NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app T).hom =
        ((NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app S).hom ≫
          (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t' := by
      simpa only [Iso.app_hom] using
        (NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).hom.naturality t'
    calc
      CochainComplex.HomComplex.precompMap ((CochainComplex.singleFunctor C 0).map ι) S ≫
          CochainComplex.HomComplex.postcompMap
            ((CochainComplex.singleFunctor C 0).obj X) t' ≫
          (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X T ≪≫
            (NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app T).hom
          = CochainComplex.HomComplex.precompMap ((CochainComplex.singleFunctor C 0).map ι) S ≫
              CochainComplex.HomComplex.postcompMap
                ((CochainComplex.singleFunctor C 0).obj X) t' ≫
              (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X T).hom ≫
                ((NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app T).hom := by
            simp only [Iso.trans_hom, Category.assoc]
      _ = CochainComplex.HomComplex.precompMap ((CochainComplex.singleFunctor C 0).map ι) S ≫
              (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X S).hom ≫
                ((CategoryTheory.preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
                    (ComplexShape.up ℤ)).map t' ≫
                  ((NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app T).hom := by
            rw [← Category.assoc
              (CochainComplex.HomComplex.postcompMap
                ((CochainComplex.singleFunctor C 0).obj X) t')
              (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X T).hom]
            rw [CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda_naturality]
            simp only [Category.assoc]
      _ = CochainComplex.HomComplex.precompMap ((CochainComplex.singleFunctor C 0).map ι) S ≫
              (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X S).hom ≫
                ((NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app S).hom ≫
                  (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t' := by
            rw [hηnat]
      _ = (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X' S).hom ≫
              (NatTrans.mapHomologicalComplex (CategoryTheory.preadditiveCoyoneda.map ι.op)
                  (ComplexShape.up ℤ)).app S ≫
                ((NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app S).hom ≫
                  (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t' := by
            rw [← Category.assoc
              (CochainComplex.HomComplex.precompMap ((CochainComplex.singleFunctor C 0).map ι) S)
              (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X S).hom]
            rw [CochainComplex.HomComplex.precompMap_single_fromSingleZeroIsoPreadditiveCoyoneda]
            simp only [Category.assoc]
      _ = (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X' S).hom ≫
              ((NatIso.mapHomologicalComplex ηX' (ComplexShape.up ℤ)).app S).hom ≫
                (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t' := by
            rw [← Category.assoc _
              ((NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app S).hom, hηmap]
      _ = (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X' S ≪≫
              (NatIso.mapHomologicalComplex ηX' (ComplexShape.up ℤ)).app S).hom ≫
            (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t' := by
            simp only [Iso.trans_hom, Category.assoc]
  set v := (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor C 0).obj X') S ((2 : ℕ) : ℤ)).symm
      (CochainComplex.HomComplex.CohomologyClass.mk z)
  have hpost : (CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor C 0).obj X') T ((2 : ℕ) : ℤ)).symm
        (Stacks.cohomologyClassPostcomp ((CochainComplex.singleFunctor C 0).obj X') t'
          ((2 : ℕ) : ℤ) (CochainComplex.HomComplex.CohomologyClass.mk z)) =
      HomologicalComplex.homologyMap
        (Stacks.homComplexPostcomp
          ((CochainComplex.singleFunctor C 0).obj X') t') ((2 : ℕ) : ℤ) v := by
    apply (CochainComplex.HomComplex.homologyAddEquiv _ T _).injective
    rw [AddEquiv.apply_symm_apply, ← Stacks.homologyAddEquiv_postcomp, AddEquiv.apply_symm_apply]
  have hpre : (CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor C 0).obj X) T ((2 : ℕ) : ℤ)).symm
        (Stacks.cohomologyClassPrecomp ((CochainComplex.singleFunctor C 0).map ι) T
          ((2 : ℕ) : ℤ) (Stacks.cohomologyClassPostcomp
            ((CochainComplex.singleFunctor C 0).obj X') t' ((2 : ℕ) : ℤ)
            (CochainComplex.HomComplex.CohomologyClass.mk z))) =
      HomologicalComplex.homologyMap
        (Stacks.homComplexPrecomp
          ((CochainComplex.singleFunctor C 0).map ι) T) ((2 : ℕ) : ℤ)
        ((CochainComplex.HomComplex.homologyAddEquiv
            ((CochainComplex.singleFunctor C 0).obj X') T ((2 : ℕ) : ℤ)).symm
          (Stacks.cohomologyClassPostcomp ((CochainComplex.singleFunctor C 0).obj X') t'
            ((2 : ℕ) : ℤ) (CochainComplex.HomComplex.CohomologyClass.mk z))) := by
    apply (CochainComplex.HomComplex.homologyAddEquiv _ T _).injective
    rw [AddEquiv.apply_symm_apply, ← Stacks.homologyAddEquiv_precomp, AddEquiv.apply_symm_apply]
  rw [hpre, hpost]
  have hpp :
      Stacks.homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X') t' ≫
        Stacks.homComplexPrecomp ((CochainComplex.singleFunctor C 0).map ι) T =
      Stacks.homComplexPrecomp ((CochainComplex.singleFunctor C 0).map ι) S ≫
        Stacks.homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X) t' := by
    ext n φ
    simp [Stacks.homComplexPrecomp, Stacks.homComplexPostcomp, Stacks.cochainPrecompAddMonoidHom]
  -- Unfold AddEquiv of mapIso to applying the underlying morphism, then
  -- (homologyFunctor.mapIso e).hom = homologyMap e.hom.
  simp only [Iso.addCommGroupIsoToAddEquiv_apply, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map]
  -- Nested applications → single homologyMap of a composite, both sides.
  have hL :
      HomologicalComplex.homologyMap
          (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X T ≪≫
            (NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app T).hom ((2 : ℕ) : ℤ)
        (HomologicalComplex.homologyMap
          (Stacks.homComplexPrecomp ((CochainComplex.singleFunctor C 0).map ι) T) ((2 : ℕ) : ℤ)
          (HomologicalComplex.homologyMap
            (Stacks.homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X') t')
            ((2 : ℕ) : ℤ) v)) =
      HomologicalComplex.homologyMap
          (Stacks.homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X') t' ≫
            Stacks.homComplexPrecomp ((CochainComplex.singleFunctor C 0).map ι) T ≫
            (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X T ≪≫
              (NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app T).hom)
          ((2 : ℕ) : ℤ) v := by
    rw [← ConcreteCategory.comp_apply
        (HomologicalComplex.homologyMap
          (Stacks.homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X') t') ((2 : ℕ) : ℤ))
        (HomologicalComplex.homologyMap
          (Stacks.homComplexPrecomp ((CochainComplex.singleFunctor C 0).map ι) T) ((2 : ℕ) : ℤ))]
    rw [← HomologicalComplex.homologyMap_comp]
    rw [← ConcreteCategory.comp_apply
        (HomologicalComplex.homologyMap
          (Stacks.homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X') t' ≫
            Stacks.homComplexPrecomp ((CochainComplex.singleFunctor C 0).map ι) T) ((2 : ℕ) : ℤ))
        (HomologicalComplex.homologyMap
          (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X T ≪≫
            (NatIso.mapHomologicalComplex ηX (ComplexShape.up ℤ)).app T).hom ((2 : ℕ) : ℤ))]
    rw [← HomologicalComplex.homologyMap_comp]
    rfl
  have hR :
      HomologicalComplex.homologyMap
          ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t') ((2 : ℕ) : ℤ)
        (HomologicalComplex.homologyMap
          (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X' S ≪≫
            (NatIso.mapHomologicalComplex ηX' (ComplexShape.up ℤ)).app S).hom
          ((2 : ℕ) : ℤ) v) =
      HomologicalComplex.homologyMap
          ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X' S ≪≫
              (NatIso.mapHomologicalComplex ηX' (ComplexShape.up ℤ)).app S).hom ≫
            (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t') ((2 : ℕ) : ℤ) v := by
    rw [← ConcreteCategory.comp_apply
        (HomologicalComplex.homologyMap
          (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X' S ≪≫
            (NatIso.mapHomologicalComplex ηX' (ComplexShape.up ℤ)).app S).hom ((2 : ℕ) : ℤ))
        (HomologicalComplex.homologyMap
          ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map t') ((2 : ℕ) : ℤ))]
    rw [← HomologicalComplex.homologyMap_comp]
  rw [hL, hR]
  -- Apply the commute square and the complex-level chain identity.
  rw [← Category.assoc
    (Stacks.homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X') t')
    (Stacks.homComplexPrecomp ((CochainComplex.singleFunctor C 0).map ι) T), hpp]
  simp only [homComplexPostcomp_eq_postcompMap, homComplexPrecomp_eq_precompMap,
    Category.assoc]
  rw [alphaIdentity_chain]

end HodgeAtoms
