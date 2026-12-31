module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains
import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

public section

open CategoryTheory MonoidalCategory

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Step 2 of assessment #184: transport the integration cocycle of a closed form on
`M × M` to `K ⊗ K` along `e.inv` and the left unitor, and pull it back along the diagonal. -/
theorem integrationCochain_prod_diagonal
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (e : (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet ≅
        (TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
          (TauCeti.smoothSingularSubcomplex I M).toSSet)
    (he_fst : e.hom ≫ CategoryTheory.SemiCartesianMonoidalCategory.fst _ _ ≫
        (TauCeti.smoothSingularSubcomplex I M).ι =
      (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩))
    (he_snd : e.hom ≫ CategoryTheory.SemiCartesianMonoidalCategory.snd _ _ ≫
        (TauCeti.smoothSingularSubcomplex I M).ι =
      (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩))
    (n : ℕ)
    (om : TauCeti.complexClosedForms (I.prod I) (M × M) n) :
    ∃ z : ((((TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
          (TauCeti.smoothSingularSubcomplex I M).toSSet).chainComplex
        ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
      (ModuleCat.of ℂ ℂ)).cycles n,
      (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
            (λ_ (ModuleCat.of ℂ ℂ)).inv).app
          (TauCeti.smoothSingularSubcomplex I M).toSSet ≫
        SSet.chainComplexMap
          (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _))
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f n ≫
        ((((TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
            (TauCeti.smoothSingularSubcomplex I M).toSSet).chainComplex
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
        (ModuleCat.of ℂ ℂ)).iCycles n z =
        TauCeti.integrationCochain (R := ℂ)
          (TauCeti.mpullback I (I.prod I) (fun y : M => (y, y)) om.val.val) ∧
      (((((TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
            (TauCeti.smoothSingularSubcomplex I M).toSSet).chainComplex
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
        (ModuleCat.of ℂ ℂ)).iCycles n z =
        (SSet.chainComplexMap e.inv ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
          ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
            (λ_ (ModuleCat.of ℂ ℂ)).hom).app
            (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet).f n ≫
          TauCeti.integrationCochain (R := ℂ) om.val.val) := by
  have hclosed : TauCeti.mextDeriv om.val.val = 0 := by
    have h := (TauCeti.mem_complexClosedForms (I.prod I) om.val).mp om.property
    have h2 := congrArg Subtype.val h
    rw [TauCeti.mextDerivₗ_apply] at h2
    exact h2
  have hsmooth : TauCeti.IsSmoothForm (I.prod I) 1 om.val.val :=
    om.val.isSmoothForm.of_le (by simp)
  let c : ((((TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet.chainComplex
      (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ (ModuleCat.of ℂ ℂ)).cycles n) :=
    HomologicalComplex.moduleCatCyclesMk _
      (TauCeti.integrationCochain (R := ℂ) om.val.val) (n + 1) (CochainComplex.next ℕ n) (by
        exact (TauCeti.ChainComplex.linearYonedaObj_d_apply n (n + 1) _).trans
          (TauCeti.d_comp_integrationCochain_eq_zero hsmooth hclosed))
  have hc0 : ((((TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet.chainComplex
        (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ (ModuleCat.of ℂ ℂ)).iCycles n c) =
      TauCeti.integrationCochain (R := ℂ) om.val.val :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  set Φ : (((TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
        (TauCeti.smoothSingularSubcomplex I M).toSSet).chainComplex
      ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))) ⟶
      ((TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet.chainComplex
        (ModuleCat.of ℂ ℂ)) :=
    SSet.chainComplexMap e.inv ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
    ((SSet.chainComplexFunctor (ModuleCat ℂ)).map (λ_ (ModuleCat.of ℂ ℂ)).hom).app
      (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet with hΦ
  set Ψ : ((TauCeti.smoothSingularSubcomplex I M).toSSet.chainComplex
        (ModuleCat.of ℂ ℂ)) ⟶
      (((TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
        (TauCeti.smoothSingularSubcomplex I M).toSSet).chainComplex
        ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))) :=
    ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
        (λ_ (ModuleCat.of ℂ ℂ)).inv).app
      (TauCeti.smoothSingularSubcomplex I M).toSSet ≫
    SSet.chainComplexMap
      (CategoryTheory.CartesianMonoidalCategory.lift
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet)
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet))
      ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) with hΨ
  have hdiagSmooth : ContMDiff I (I.prod I) ∞ (fun y : M => (y, y)) :=
    contMDiff_id.prodMk contMDiff_id
  set smoothDiag := TauCeti.smoothSingularSubcomplexMap (fun y : M => (y, y)) hdiagSmooth
    with hsmoothDiag
  have hsmoothDiag_ι : smoothDiag ≫
        (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).ι =
      (TauCeti.smoothSingularSubcomplex I M).ι ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨fun y : M => (y, y), hdiagSmooth.continuous⟩) :=
    TauCeti.smoothSingularSubcomplexMap_ι hdiagSmooth
  have hdiag_fst_top : TopCat.ofHom ⟨fun y : M => (y, y), hdiagSmooth.continuous⟩ ≫
        TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ = 𝟙 (TopCat.of M) := by
    ext y
    rfl
  have hdiag_snd_top : TopCat.ofHom ⟨fun y : M => (y, y), hdiagSmooth.continuous⟩ ≫
        TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ = 𝟙 (TopCat.of M) := by
    ext y
    rfl
  have hdiag_e : smoothDiag ≫ e.hom =
      CategoryTheory.CartesianMonoidalCategory.lift
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet)
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet) := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · apply (CategoryTheory.cancel_mono (TauCeti.smoothSingularSubcomplex I M).ι).mp
      simp only [Category.assoc, CategoryTheory.CartesianMonoidalCategory.lift_fst,
        Category.id_comp]
      rw [he_fst, ← Category.assoc, hsmoothDiag_ι, Category.assoc,
        ← CategoryTheory.Functor.map_comp, hdiag_fst_top, CategoryTheory.Functor.map_id,
        Category.comp_id]
    · apply (CategoryTheory.cancel_mono (TauCeti.smoothSingularSubcomplex I M).ι).mp
      simp only [Category.assoc, CategoryTheory.CartesianMonoidalCategory.lift_snd,
        Category.id_comp]
      rw [he_snd, ← Category.assoc, hsmoothDiag_ι, Category.assoc,
        ← CategoryTheory.Functor.map_comp, hdiag_snd_top, CategoryTheory.Functor.map_id,
        Category.comp_id]
  have hdiag_inv : CategoryTheory.CartesianMonoidalCategory.lift
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet)
        (𝟙 (TauCeti.smoothSingularSubcomplex I M).toSSet) ≫ e.inv = smoothDiag := by
    rw [← hdiag_e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hchain_f : Ψ.f n ≫ Φ.f n =
      (SSet.chainComplexMap smoothDiag (ModuleCat.of ℂ ℂ)).f n := by
    rw [hΨ, hΦ]
    simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [SSet.chainComplexMap_f_comp_assoc,
      SSet.chainComplexMap_f_chainComplexFunctor_map_app_f]
    have hcu_mu : (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
          (λ_ (ModuleCat.of ℂ ℂ)).inv).app
        (TauCeti.smoothSingularSubcomplex I M).toSSet).f n ≫
        (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
          (λ_ (ModuleCat.of ℂ ℂ)).hom).app
        (TauCeti.smoothSingularSubcomplex I M).toSSet).f n = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, ← NatTrans.comp_app,
        ← CategoryTheory.Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        HomologicalComplex.id_f]
    rw [← Category.assoc, hcu_mu, Category.id_comp, hdiag_inv]
  refine ⟨HomologicalComplex.cyclesMap
    ((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map Φ.op) n c, ?_, ?_⟩
  · have h := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply Φ n c
    rw [hc0] at h
    refine Eq.trans (b := Ψ.f n ≫ (Φ.f n ≫
      TauCeti.integrationCochain (R := ℂ) om.val.val)) ?_ ?_
    · exact congrArg (fun t => Ψ.f n ≫ t) h
    · rw [← Category.assoc, hchain_f]
      exact TauCeti.integrationCochain_naturality hdiagSmooth om.val.val
  · have h := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply Φ n c
    rw [hc0] at h
    exact h

end HodgeAtoms
