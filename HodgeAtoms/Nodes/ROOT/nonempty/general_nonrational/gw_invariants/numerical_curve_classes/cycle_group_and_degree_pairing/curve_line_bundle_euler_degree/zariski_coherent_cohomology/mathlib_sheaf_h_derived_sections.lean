module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.Algebra.Homology.LinearHomComplex.Basic

public section

universe w' v u

open CategoryTheory CategoryTheory.Limits Opposite

open CochainComplex.HomComplex in
/-- For a morphism `φ` of injective resolutions of sheaves over `g`, postcomposition of Ext classes
out of the constant sheaf with `g` corresponds, on cohomology classes of Hom complexes, to the
homology map of `HomComplex K (-)` applied to `φ.hom'`, where `K` is the constant sheaf in
degree zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.ext_map_resolution_hom"]
theorem ext_map_resolution_hom
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v})]
    {F G : Sheaf J AddCommGrpCat.{max u v}} (R : InjectiveResolution F)
    (S : InjectiveResolution G) {g : F ⟶ G} (φ : InjectiveResolution.Hom R S g) (n : ℕ)
    (x : Abelian.Ext ((constantSheaf J AddCommGrpCat.{max u v}).obj
      (AddCommGrpCat.of (ULift.{max u v} ℤ))) F n) :
    S.extEquivCohomologyClass (x.comp (Abelian.Ext.mk₀ g) (add_zero n)) =
      homologyAddEquiv ((CochainComplex.singleFunctor _ 0).obj
          ((constantSheaf J AddCommGrpCat.{max u v}).obj
            (AddCommGrpCat.of (ULift.{max u v} ℤ)))) S.cochainComplex (n : ℤ)
        ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (n : ℤ)).map
          (((TauCeti.linearHomComplexFunctor ℤ).obj (op ((CochainComplex.singleFunctor _ 0).obj
            ((constantSheaf J AddCommGrpCat.{max u v}).obj
              (AddCommGrpCat.of (ULift.{max u v} ℤ))))) ⋙
            (forget₂ (ModuleCat.{max u v} ℤ) AddCommGrpCat.{max u v}).mapHomologicalComplex
              (ComplexShape.up ℤ)).map φ.hom')
          ((homologyAddEquiv ((CochainComplex.singleFunctor _ 0).obj
            ((constantSheaf J AddCommGrpCat.{max u v}).obj
              (AddCommGrpCat.of (ULift.{max u v} ℤ)))) R.cochainComplex
            (n : ℤ)).symm (R.extEquivCohomologyClass x))) := by
  obtain ⟨fx, hfx, rfl⟩ := R.extMk_surjective x (n + 1) rfl
  have hcls : ∀ (X : Sheaf J AddCommGrpCat.{max u v})
      (z : Cocycle ((CochainComplex.singleFunctor _ 0).obj X) R.cochainComplex n),
      homologyAddEquiv ((CochainComplex.singleFunctor _ 0).obj X) S.cochainComplex n
        ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
          (((TauCeti.linearHomComplexFunctor ℤ).obj (op ((CochainComplex.singleFunctor _ 0).obj X)) ⋙
            (forget₂ (ModuleCat.{max u v} ℤ) AddCommGrpCat.{max u v}).mapHomologicalComplex
              (ComplexShape.up ℤ)).map φ.hom')
          ((homologyAddEquiv ((CochainComplex.singleFunctor _ 0).obj X) R.cochainComplex
            n).symm (CohomologyClass.mk z))) =
        CohomologyClass.mk (z.postcomp φ.hom') := by
    intro X z
    let ψ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
      (((TauCeti.linearHomComplexFunctor ℤ).obj (op ((CochainComplex.singleFunctor _ 0).obj X)) ⋙
            (forget₂ (ModuleCat.{max u v} ℤ) AddCommGrpCat.{max u v}).mapHomologicalComplex
              (ComplexShape.up ℤ)).map φ.hom')
    let γ := ShortComplex.leftHomologyMapData ψ
      (leftHomologyData ((CochainComplex.singleFunctor _ 0).obj X) R.cochainComplex n)
      (leftHomologyData ((CochainComplex.singleFunctor _ 0).obj X) S.cochainComplex n)
    have h := ConcreteCategory.congr_hom γ.homologyMap_comm
      ((homologyAddEquiv ((CochainComplex.singleFunctor _ 0).obj X) R.cochainComplex n).symm
        (CohomologyClass.mk z))
    have h1 : γ.φK z = z.postcomp φ.hom' := by
      have hi := ConcreteCategory.congr_hom γ.commi (show (leftHomologyData
        ((CochainComplex.singleFunctor _ 0).obj X) R.cochainComplex n).K from z)
      refine Cocycle.ext (hi.trans ?_)
      exact TauCeti.linearHomComplexPostcomp_f_apply (R := ℤ) _ _ _ _
    have h2 : γ.φH (CohomologyClass.mk z) = CohomologyClass.mk (z.postcomp φ.hom') := by
      have := ConcreteCategory.congr_hom γ.commπ (show (leftHomologyData
        ((CochainComplex.singleFunctor _ 0).obj X) R.cochainComplex n).K from z)
      rw [← h1]
      exact this
    refine h.trans (Eq.trans ?_ h2)
    change γ.φH ((homologyAddEquiv ((CochainComplex.singleFunctor _ 0).obj X)
      R.cochainComplex n) ((homologyAddEquiv ((CochainComplex.singleFunctor _ 0).obj X)
        R.cochainComplex n).symm _)) = _
    rw [AddEquiv.apply_symm_apply]
  have hfx' : (fx ≫ φ.hom.f n) ≫ S.cocomplex.d n (n + 1) = 0 := by
    simp [reassoc_of% hfx]
  have hcond : ∀ {X Y₁ : Sheaf J AddCommGrpCat.{max u v}} (R' : InjectiveResolution Y₁)
      (k : X ⟶ R'.cocomplex.X n),
      k ≫ R'.cocomplex.d n (n + 1) = 0 →
      (k ≫ (R'.cochainComplexXIso (n : ℤ) n rfl).inv) ≫
        R'.cochainComplex.d (n : ℤ) ((n + 1 : ℕ) : ℤ) = 0 := by
    intro X Y₁ R' k hk
    rw [R'.cochainComplex_d (n : ℤ) ((n + 1 : ℕ) : ℤ) n (n + 1) rfl rfl]
    simp [reassoc_of% hk]
  have hz : Cocycle.fromSingleMk ((fx ≫ φ.hom.f n) ≫ (S.cochainComplexXIso (n : ℤ) n rfl).inv)
        (zero_add _) ((n + 1 : ℕ) : ℤ) (by lia) (hcond S _ hfx') =
      (Cocycle.fromSingleMk (fx ≫ (R.cochainComplexXIso (n : ℤ) n rfl).inv) (zero_add _)
        ((n + 1 : ℕ) : ℤ) (by lia) (hcond R _ hfx)).postcomp φ.hom' := by
    rw [← Cocycle.fromSingleMk_postcomp]
    congr 1
    simp [φ.hom'_f (n : ℤ) n rfl]
  have hmap : (R.extMk fx (n + 1) rfl hfx).comp (Abelian.Ext.mk₀ g) (add_zero n) =
      S.extMk (fx ≫ φ.hom.f n) (n + 1) rfl hfx' :=
    InjectiveResolution.extMk_comp_mk₀ fx (n + 1) rfl hfx φ
  rw [hmap, R.extEquivCohomologyClass_extMk fx (n + 1) rfl hfx,
    S.extEquivCohomologyClass_extMk (fx ≫ φ.hom.f n) (n + 1) rfl hfx']
  exact (congrArg _ hz).trans (hcls _ _).symm

