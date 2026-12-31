module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
import HodgeConjecture.Mathlib.Algebra.Homology.DerivedCategory.KInjectiveHom
import Other.Algebra.Homology.HomComplexPostcompNaturality
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Instance search no longer finds additivity of global sections when the space is written
`TopCat.of T`; restate it for that form. -/
local instance globalSectionsFunctor_additive_ofTop {T : Type} [TopologicalSpace T] :
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of T)).Additive :=
  (fun (Y : TopCat) => (inferInstance :
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) (TopCat.of T)

/-- The global-sections edge into analytic hypercohomology (inverse of the library
K-injective comparison) is natural in the complex. -/
@[blueprint "analytic_flasque_hypercohomology_edge"]
theorem analyticFlasqueHypercohomologyEdge
    (X : Over (Spec (CommRingCat.of ℂ)))
    (B B' : CochainComplex (AnalyticAdditiveSheaf X) ℤ)
    [B.IsKInjective] [B'.IsKInjective]
    (f : B ⟶ B') (n : ℤ)
    (x : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) B).homology n) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : G.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
    hypercohomologyMap X f n
        ((hypercohomologyAddEquivGlobalSectionsKInjective X B n).symm x) =
      (hypercohomologyAddEquivGlobalSectionsKInjective X B' n).symm
        ((ConcreteCategory.hom
          (HomologicalComplex.homologyMap
            ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n)) x) := by
  intro T G
  have hnat := hypercohomologyAddEquivGlobalSectionsKInjective_naturality X B B' f n
      ((hypercohomologyAddEquivGlobalSectionsKInjective X B n).symm x)
  rw [AddEquiv.apply_symm_apply] at hnat
  exact (AddEquiv.eq_symm_apply _).2 hnat

variable (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]

/-- Evaluation of a Hom-complex cocycle in global-sections homology is natural in the
target complex. -/
theorem cocycleEval_postcomp
    (B B' : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (f : B ⟶ B') (n : ℤ)
    (w : CochainComplex.HomComplex.Cocycle
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n) :
    HomologicalComplex.homologyMap
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint X)) B').hom n
        ((CochainComplex.HomComplex.homologyAddEquiv
          (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B' n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk (w.postcomp f))) =
      HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
          (TopCat.of (ComplexPoint X))).mapHomologicalComplex (ComplexShape.up ℤ)).map f) n
        (HomologicalComplex.homologyMap
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint X)) B).hom n
          ((CochainComplex.HomComplex.homologyAddEquiv
            (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n).symm
            (CochainComplex.HomComplex.CohomologyClass.mk w))) := by
  let Γ := (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
    (TopCat.of (ComplexPoint X))).mapHomologicalComplex (ComplexShape.up ℤ)
  let evL := TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections
    (TopCat.of (ComplexPoint X)) B
  let evM := TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections
    (TopCat.of (ComplexPoint X)) B'
  let y := (CochainComplex.HomComplex.homologyAddEquiv
    (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n).symm
    (CochainComplex.HomComplex.CohomologyClass.mk w)
  let y' := (CochainComplex.HomComplex.homologyAddEquiv
    (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B' n).symm
    (CochainComplex.HomComplex.CohomologyClass.mk (w.postcomp f))
  have hy : HomologicalComplex.homologyMap (CochainComplex.HomComplex.postcompMap
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) f) n y = y' := by
    apply (CochainComplex.HomComplex.homologyAddEquiv
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B' n).injective
    rw [CochainComplex.HomComplex.homologyAddEquiv_postcompMap]
    simp only [y, y', AddEquiv.apply_symm_apply, CochainComplex.HomComplex.postcompClass_mk]
  have hEval : CochainComplex.HomComplex.postcompMap
        (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) f ≫ evM.hom =
      evL.hom ≫ Γ.map f :=
    TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections_naturality
      (TopCat.of (ComplexPoint X)) f
  have hNat := (HomologicalComplex.homologyMap_comp (CochainComplex.HomComplex.postcompMap
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) f) evM.hom n).symm.trans
    ((congrArg (fun g => HomologicalComplex.homologyMap g n) hEval).trans
      (HomologicalComplex.homologyMap_comp evL.hom (Γ.map f) n))
  change HomologicalComplex.homologyMap evM.hom n y' =
    HomologicalComplex.homologyMap (Γ.map f) n (HomologicalComplex.homologyMap evL.hom n y)
  rw [← hy]
  exact ConcreteCategory.congr_hom hNat y

/-- The hypercohomology class of a Hom-complex cocycle maps under a cochain map to the
class of the postcomposed cocycle. -/
theorem cocycleClass_hypercohomologyMap
    (B B' : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (f : B ⟶ B') (n : ℤ)
    (w : CochainComplex.HomComplex.Cocycle
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n) :
    hypercohomologyMap X f n
      (Localization.SmallShiftedHom.mk (analyticQuasiIsomorphisms X)
        ((constantIntegerSheafComplexIntIsoSingle X).hom ≫
          CochainComplex.HomComplex.Cocycle.equivHomShift.symm w)) =
    Localization.SmallShiftedHom.mk (analyticQuasiIsomorphisms X)
      ((constantIntegerSheafComplexIntIsoSingle X).hom ≫
        CochainComplex.HomComplex.Cocycle.equivHomShift.symm (w.postcomp f)) := by
  let : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
  let W := analyticQuasiIsomorphisms X
  let Q := DerivedCategory.Q (C := AnalyticAdditiveSheaf X)
  let a : ShiftedHom (constantIntegerSheafComplexInt X) B n :=
    (constantIntegerSheafComplexIntIsoSingle X).hom ≫
      CochainComplex.HomComplex.Cocycle.equivHomShift.symm w
  let b : ShiftedHom (constantIntegerSheafComplexInt X) B' n :=
    (constantIntegerSheafComplexIntIsoSingle X).hom ≫
      CochainComplex.HomComplex.Cocycle.equivHomShift.symm (w.postcomp f)
  let zB : Hypercohomology X B n := Localization.SmallShiftedHom.mk W a
  let zB' : Hypercohomology X B' n := Localization.SmallShiftedHom.mk W b
  have ha : hypercohomologyAddEquivDerived X B n zB = a.map Q :=
    Localization.SmallShiftedHom.equiv_mk W Q a
  have hb : hypercohomologyAddEquivDerived X B' n zB' = b.map Q :=
    Localization.SmallShiftedHom.equiv_mk W Q b
  have hf : hypercohomologyMap X f n zB = zB' := by
    apply (hypercohomologyAddEquivDerived X B' n).injective
    rw [hypercohomologyAddEquivDerived_naturality, ha, hb]
    change a.map Q ≫ (Q.map f)⟦n⟧' = b.map Q
    dsimp only [a, b]
    rw [CochainComplex.HomComplex.Cocycle.equivHomShift_symm_postcomp]
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc,
      Functor.commShiftIso_hom_naturality]
  exact hf

/-- The global-sections comparison from a fixed K-injective resolution sends the class of
a Hom-complex cocycle to its evaluation in global-sections homology. -/
theorem hypercohomologyAddEquivGlobalSectionsOfResolution_cocycleClass
    (B I : CochainComplex (AnalyticAdditiveSheaf X) ℤ) [I.IsKInjective]
    (i : B ⟶ I) [QuasiIso i]
    [QuasiIso (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
      (TopCat.of (ComplexPoint X))).mapHomologicalComplex (ComplexShape.up ℤ)).map i)]
    (n : ℤ)
    (w : CochainComplex.HomComplex.Cocycle
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n) :
    hypercohomologyAddEquivGlobalSectionsOfResolution X B I i n
        (Localization.SmallShiftedHom.mk (analyticQuasiIsomorphisms X)
          ((constantIntegerSheafComplexIntIsoSingle X).hom ≫
            CochainComplex.HomComplex.Cocycle.equivHomShift.symm w)) =
      HomologicalComplex.homologyMap
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint X)) B).hom n
        ((CochainComplex.HomComplex.homologyAddEquiv
          (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk w)) := by
  let : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
  let W := analyticQuasiIsomorphisms X
  let A₀ := TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))
  let e := constantIntegerSheafComplexIntIsoSingle X
  let Q := DerivedCategory.Q (C := AnalyticAdditiveSheaf X)
  let Γ := (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
    (TopCat.of (ComplexPoint X))).mapHomologicalComplex (ComplexShape.up ℤ)
  let eval (L : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (v : CochainComplex.HomComplex.Cocycle A₀ L n) :=
    HomologicalComplex.homologyMap (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections
      (TopCat.of (ComplexPoint X)) L).hom n
      ((CochainComplex.HomComplex.homologyAddEquiv A₀ L n).symm
        (CochainComplex.HomComplex.CohomologyClass.mk v))
  have hEvalPost : ∀ {L M : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
      (j : L ⟶ M) (v : CochainComplex.HomComplex.Cocycle A₀ L n),
      eval M (v.postcomp j) = HomologicalComplex.homologyMap (Γ.map j) n (eval L v) :=
    fun j v => cocycleEval_postcomp X _ _ j n v
  have hCancel {L J : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
      (j : L ⟶ J) [QuasiIso (Γ.map j)] (v : CochainComplex.HomComplex.Cocycle A₀ L n) :
      (asIso (HomologicalComplex.homologyMap (Γ.map j) n)).inv (eval J (v.postcomp j)) =
        eval L v := by
    rw [hEvalPost j v]
    exact Iso.hom_inv_id_apply (asIso (HomologicalComplex.homologyMap (Γ.map j) n)) (eval L v)
  have hShift {L J : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
      (j : L ⟶ J) (v : CochainComplex.HomComplex.Cocycle A₀ L n) :
      Q.map e.inv ≫
        (ShiftedHom.map (e.hom ≫ CochainComplex.HomComplex.Cocycle.equivHomShift.symm v) Q ≫
          (Q.map j)⟦n⟧') =
        ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm (v.postcomp j)) Q := by
    rw [CochainComplex.HomComplex.Cocycle.equivHomShift_symm_postcomp]
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp,
      CategoryTheory.Functor.commShiftIso_hom_naturality]
  let a : ShiftedHom (constantIntegerSheafComplexInt X) B n :=
    e.hom ≫ CochainComplex.HomComplex.Cocycle.equivHomShift.symm w
  have hDerived :
      hypercohomologyAddEquivDerived X B n (Localization.SmallShiftedHom.mk W a) =
        a.map Q := Localization.SmallShiftedHom.equiv_mk W Q a
  have hClass :
      CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass A₀ I n
        (Q.map e.inv ≫ a.map Q ≫ (Q.map i)⟦n⟧') =
          CochainComplex.HomComplex.CohomologyClass.mk (w.postcomp i) := by
    apply (CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass A₀ I n).symm.injective
    rw [AddEquiv.symm_apply_apply,
      CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk]
    exact hShift i w
  change hypercohomologyAddEquivGlobalSectionsOfResolution X B I i n
      (Localization.SmallShiftedHom.mk W a) = eval B w
  rw [hypercohomologyAddEquivGlobalSectionsOfResolution.eq_def]
  simp only [AddEquiv.trans_apply, isoHomCongrAddEquiv_apply, Iso.refl_hom, Iso.refl_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Category.id_comp, Category.comp_id,
    CategoryTheory.asIso_hom, hDerived]
  change (asIso (HomologicalComplex.homologyMap (Γ.map i) n)).inv
      (HomologicalComplex.homologyMap
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint X)) I).hom n
        ((CochainComplex.HomComplex.homologyAddEquiv A₀ I n).symm
          (CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass A₀ I n
            (Q.map e.inv ≫ a.map Q ≫ (Q.map i)⟦n⟧')))) = eval B w
  rw [hClass]
  exact hCancel i w

/-- The flasque global-sections comparison sends the class of a Hom-complex cocycle to
its evaluation in global-sections homology. -/
theorem hypercohomologyAddEquivGlobalSections_cocycleClass
    (B : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (NB : ℤ) [B.IsStrictlyGE NB]
    (hB : ∀ q, (B.X q).IsFlasque) (n : ℤ)
    (w : CochainComplex.HomComplex.Cocycle
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n) :
    hypercohomologyAddEquivGlobalSections X B NB hB n
        (Localization.SmallShiftedHom.mk (analyticQuasiIsomorphisms X)
          ((constantIntegerSheafComplexIntIsoSingle X).hom ≫
            CochainComplex.HomComplex.Cocycle.equivHomShift.symm w)) =
      HomologicalComplex.homologyMap
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint X)) B).hom n
        ((CochainComplex.HomComplex.homologyAddEquiv
          (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk w)) := by
  rw [hypercohomologyAddEquivGlobalSections.eq_def]
  simp only [hypercohomologyAddEquivGlobalSectionsOfResolution_cocycleClass]

/-- The precomposition form of a cocycle class is the small shifted morphism of the
cocycle. -/
theorem cocycleClass_precompEquiv_toSmallShiftedHom
    (B : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (n : ℤ)
    (w : CochainComplex.HomComplex.Cocycle
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n) :
    (Localization.SmallShiftedHom.precompEquiv
      (constantIntegerSheafComplexIntIsoSingle X).hom
      ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance))
      (CochainComplex.HomComplex.CohomologyClass.toSmallShiftedHom
        (CochainComplex.HomComplex.CohomologyClass.mk w)) =
    Localization.SmallShiftedHom.mk (analyticQuasiIsomorphisms X)
      ((constantIntegerSheafComplexIntIsoSingle X).hom ≫
        CochainComplex.HomComplex.Cocycle.equivHomShift.symm w) := by
  haveI : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
  apply (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X)
    DerivedCategory.Q).injective
  simp only [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀,
    Localization.SmallShiftedHom.equiv_mk,
    CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk,
    CochainComplex.HomComplex.CohomologyClass.toSmallShiftedHom_mk,
    Localization.SmallShiftedHom.precompEquiv_apply, ShiftedHom.mk₀_comp,
    ShiftedHom.map, Functor.map_comp, Category.assoc]

/-- Naturality of the flasque global-sections comparison on cocycle classes. -/
theorem hypercohomologyAddEquivGlobalSections_hypercohomologyMap_cocycleClass
    (B B' : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (NB NB' : ℤ)
    [B.IsStrictlyGE NB] [B'.IsStrictlyGE NB']
    (hB : ∀ q, (B.X q).IsFlasque) (hB' : ∀ q, (B'.X q).IsFlasque)
    (f : B ⟶ B') (n : ℤ)
    (w : CochainComplex.HomComplex.Cocycle
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n) :
    hypercohomologyAddEquivGlobalSections X B' NB' hB' n
        (hypercohomologyMap X f n
          (Localization.SmallShiftedHom.mk (analyticQuasiIsomorphisms X)
            ((constantIntegerSheafComplexIntIsoSingle X).hom ≫
              CochainComplex.HomComplex.Cocycle.equivHomShift.symm w))) =
      HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
          (TopCat.of (ComplexPoint X))).mapHomologicalComplex (ComplexShape.up ℤ)).map f) n
        (hypercohomologyAddEquivGlobalSections X B NB hB n
          (Localization.SmallShiftedHom.mk (analyticQuasiIsomorphisms X)
            ((constantIntegerSheafComplexIntIsoSingle X).hom ≫
              CochainComplex.HomComplex.Cocycle.equivHomShift.symm w))) := by
  rw [cocycleClass_hypercohomologyMap, hypercohomologyAddEquivGlobalSections_cocycleClass,
    hypercohomologyAddEquivGlobalSections_cocycleClass]
  exact cocycleEval_postcomp X B B' f n w

end HodgeAtoms
