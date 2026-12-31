module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open TopologicalSpace CochainComplex.HomComplex

/-- Rational evaluation after a map: if a hypercohomology class is represented by a cocycle
from the integer constant single complex, then the chosen rational global-sections comparison
of its image under a map to the rational singular-cochain complex equals the global-sections
homology map applied to the evaluation of the cocycle. -/
@[blueprint "sheaf_hypercohomology_cochain_map_compatibility_rational_evaluation"]
theorem sheafHypercohomologyCochainMapCompatibility_rationalEvaluation
    (X : Over (Spec (CommRingCat.of ℂ)))
    [T2Space (ComplexPoint X)] [∀ U : Opens (ComplexPoint X), ParacompactSpace U]
    (K : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (n : ℤ)
    (η : Hypercohomology X K n)
    (z : Cocycle (TopCat.Sheaf.integerConstantSingleComplex
      (TopCat.of (ComplexPoint X))) K n)
    (f : K ⟶ singularCochainSheafComplexInt X ℚ) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : G.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
          Y).Additive)) T
    letI : HasDerivedCategory (AnalyticAdditiveSheaf X) :=
      HasDerivedCategory.standard _
    (DerivedCategory.Q.map (constantIntegerSheafComplexIntIsoSingle X).inv ≫
        hypercohomologyAddEquivDerived X K n η =
      ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q) →
    rationalSingularCochainHypercohomologyAddEquivGlobalSections X n
        (hypercohomologyMap X f n η) =
      HomologicalComplex.homologyMap
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n
        (HomologicalComplex.homologyMap
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T K).hom n
          ((homologyAddEquiv (TopCat.Sheaf.integerConstantSingleComplex T) K n).symm
            (CohomologyClass.mk z))) := by
  dsimp only
  intro hz
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  let : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  let Γ := G.mapHomologicalComplex (ComplexShape.up ℤ)
  let S := singularCochainSheafComplexInt X ℚ
  let A := constantIntegerSheafComplexInt X
  let : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _

  let W := analyticQuasiIsomorphisms X
  let A₀ := TopCat.Sheaf.integerConstantSingleComplex T
  let e := constantIntegerSheafComplexIntIsoSingle X
  let Q := DerivedCategory.Q (C := AnalyticAdditiveSheaf X)
  let eval (L : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (w : Cocycle A₀ L n) :=
    HomologicalComplex.homologyMap (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T L).hom n
      ((homologyAddEquiv A₀ L n).symm (CohomologyClass.mk w))
  have hz' : Q.map e.inv ≫ hypercohomologyAddEquivDerived X K n η =
      ShiftedHom.map (Cocycle.equivHomShift.symm z) Q := hz
  have hEvalPost {L M : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
      (i : L ⟶ M) (w : Cocycle A₀ L n) :
      eval M (w.postcomp i) = HomologicalComplex.homologyMap (Γ.map i) n (eval L w) := by
    let evL := TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T L
    let evM := TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T M
    let y := (homologyAddEquiv A₀ L n).symm (CohomologyClass.mk w)
    let y' := (homologyAddEquiv A₀ M n).symm (CohomologyClass.mk (w.postcomp i))
    have hy : HomologicalComplex.homologyMap (postcompMap A₀ i) n y = y' := by
      apply (homologyAddEquiv A₀ M n).injective
      rw [homologyAddEquiv_postcompMap]
      simp only [y, y', AddEquiv.apply_symm_apply, postcompClass_mk]
    have hEval : postcompMap A₀ i ≫ evM.hom = evL.hom ≫ Γ.map i :=
      TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections_naturality T i
    have hNat := (HomologicalComplex.homologyMap_comp (postcompMap A₀ i) evM.hom n).symm.trans
      ((congrArg (fun g => HomologicalComplex.homologyMap g n) hEval).trans
        (HomologicalComplex.homologyMap_comp evL.hom (Γ.map i) n))
    change HomologicalComplex.homologyMap evM.hom n y' =
      HomologicalComplex.homologyMap (Γ.map i) n (HomologicalComplex.homologyMap evL.hom n y)
    rw [← hy]
    exact ConcreteCategory.congr_hom hNat y
  have hCancel {L I : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
      (i : L ⟶ I) [QuasiIso (Γ.map i)] (w : Cocycle A₀ L n) :
      (asIso (HomologicalComplex.homologyMap (Γ.map i) n)).inv (eval I (w.postcomp i)) =
        eval L w := by
    rw [hEvalPost i w]
    exact Iso.hom_inv_id_apply (asIso (HomologicalComplex.homologyMap (Γ.map i) n)) (eval L w)
  have hShift {L I : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
      (i : L ⟶ I) (w : Cocycle A₀ L n) :
      Q.map e.inv ≫
        (ShiftedHom.map (e.hom ≫ Cocycle.equivHomShift.symm w) Q ≫ (Q.map i)⟦n⟧') =
        ShiftedHom.map (Cocycle.equivHomShift.symm (w.postcomp i)) Q := by
    rw [Cocycle.equivHomShift_symm_postcomp]
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp,
      CategoryTheory.Functor.commShiftIso_hom_naturality]
  have hRationalOfResolution (I : CochainComplex (AnalyticAdditiveSheaf X) ℤ)
      [I.IsKInjective] (i : S ⟶ I) [QuasiIso i] [QuasiIso (Γ.map i)]
      (w : Cocycle A₀ S n) :
      rationalSingularCochainHypercohomologyAddEquivGlobalSectionsOfResolution X I i n
        (Localization.SmallShiftedHom.mk W
          (e.hom ≫ Cocycle.equivHomShift.symm w : ShiftedHom A S n)) = eval S w := by
    let a : ShiftedHom A S n := e.hom ≫ Cocycle.equivHomShift.symm w
    have hi : W i := (HomologicalComplex.mem_quasiIso_iff i).2 inferInstance
    have he : W e.inv := (HomologicalComplex.mem_quasiIso_iff e.inv).2 inferInstance
    let post := Localization.SmallShiftedHom.postcompEquiv (X := A) (a := n) i hi
    let pre := Localization.SmallShiftedHom.precompEquiv (Z := I) (a := n) e.inv he
    let eClass : CohomologyClass A₀ I n ≃ Localization.SmallShiftedHom.{1} W A₀ I n :=
      CohomologyClass.equivOfIsKInjective
    have hClass : eClass.symm (pre (post (.mk W a))) = CohomologyClass.mk (w.postcomp i) := by
      apply eClass.injective
      rw [Equiv.apply_symm_apply]
      apply (Localization.SmallShiftedHom.equiv W Q).injective
      change Localization.SmallShiftedHom.equiv W Q
        (pre (post (.mk W a))) = Localization.SmallShiftedHom.equiv W Q
          (CohomologyClass.mk (w.postcomp i)).toSmallShiftedHom
      simp only [pre, post, Localization.SmallShiftedHom.precompEquiv_apply,
        Localization.SmallShiftedHom.postcompEquiv_apply, Localization.SmallShiftedHom.equiv_comp,
        Localization.SmallShiftedHom.equiv_mk₀, Localization.SmallShiftedHom.equiv_mk,
        ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
      have hLocalized : Localization.SmallShiftedHom.equiv W Q
          (CohomologyClass.mk (w.postcomp i)).toSmallShiftedHom =
            ShiftedHom.map (Cocycle.equivHomShift.symm (w.postcomp i)) Q :=
        CohomologyClass.equiv_toSmallShiftedHom_mk (w.postcomp i)
      exact (hShift i w).trans hLocalized.symm
    change rationalSingularCochainHypercohomologyAddEquivGlobalSectionsOfResolution X I i n
      (Localization.SmallShiftedHom.mk W a) = _
    rw [rationalSingularCochainHypercohomologyAddEquivGlobalSectionsOfResolution.eq_def]
    simp only [AddEquiv.trans_apply, AddEquiv.coe_mk, AddEquiv.symm_mk]
    change (asIso (HomologicalComplex.homologyMap (Γ.map i) n)).inv
        (HomologicalComplex.homologyMap
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T I).hom n
          ((homologyAddEquiv A₀ I n).symm (eClass.symm (pre (post (.mk W a)))))) = _
    rw [hClass]
    exact hCancel i w
  have hSgen (w : Cocycle A₀ S n) :
      rationalSingularCochainHypercohomologyAddEquivGlobalSections X n
        (Localization.SmallShiftedHom.mk W
          (e.hom ≫ Cocycle.equivHomShift.symm w : ShiftedHom A S n)) = eval S w := by
    rw [rationalSingularCochainHypercohomologyAddEquivGlobalSections.eq_def]
    simp only [hRationalOfResolution]
  have hη : hypercohomologyAddEquivDerived X K n η =
      ShiftedHom.map (e.hom ≫ Cocycle.equivHomShift.symm z) Q := by
    calc hypercohomologyAddEquivDerived X K n η
        = Q.map e.hom ≫ (Q.map e.inv ≫ hypercohomologyAddEquivDerived X K n η) := by
          rw [← Category.assoc, ← Functor.map_comp, e.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.id_comp]
      _ = Q.map e.hom ≫ ShiftedHom.map (Cocycle.equivHomShift.symm z) Q := by rw [hz']
      _ = ShiftedHom.map (e.hom ≫ Cocycle.equivHomShift.symm z) Q := by
          simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  have hf : hypercohomologyMap X f n η =
      Localization.SmallShiftedHom.mk W
        (e.hom ≫ Cocycle.equivHomShift.symm (z.postcomp f) : ShiftedHom A S n) := by
    apply (hypercohomologyAddEquivDerived X S n).injective
    rw [hypercohomologyAddEquivDerived_naturality, hη]
    have hb : hypercohomologyAddEquivDerived X S n
        (Localization.SmallShiftedHom.mk W
          (e.hom ≫ Cocycle.equivHomShift.symm (z.postcomp f) : ShiftedHom A S n)) =
        ShiftedHom.map (e.hom ≫ Cocycle.equivHomShift.symm (z.postcomp f)) Q :=
      Localization.SmallShiftedHom.equiv_mk W Q _
    rw [hb]
    change ShiftedHom.map (e.hom ≫ Cocycle.equivHomShift.symm z) Q ≫ (Q.map f)⟦n⟧' =
      ShiftedHom.map (e.hom ≫ Cocycle.equivHomShift.symm (z.postcomp f)) Q
    rw [Cocycle.equivHomShift_symm_postcomp]
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc,
      Functor.commShiftIso_hom_naturality]
  change rationalSingularCochainHypercohomologyAddEquivGlobalSections X n
      (hypercohomologyMap X f n η) =
    HomologicalComplex.homologyMap (Γ.map f) n (eval K z)
  rw [hf, hSgen (z.postcomp f)]
  exact hEvalPost f z

end
