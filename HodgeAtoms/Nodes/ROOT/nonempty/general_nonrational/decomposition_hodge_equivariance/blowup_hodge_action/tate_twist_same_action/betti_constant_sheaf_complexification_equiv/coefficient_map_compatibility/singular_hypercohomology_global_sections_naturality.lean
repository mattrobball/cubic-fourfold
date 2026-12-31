module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace CochainComplex.HomComplex

namespace HodgeAtoms.TwistInvariance

/-- Naturality from the rational singular resolution to a bounded-below flasque complex.
The Hausdorff and open-paracompact hypotheses are on T, the analytic-topology complex-point space. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.constant_sheaf_to_raw.hypercohomology_naturality"]
theorem rationalSingularHypercohomology_globalSections_naturality
    (X : Over (Spec (CommRingCat.of ℂ)))
    [T2Space (ComplexPoint X)] [∀ U : Opens (ComplexPoint X), ParacompactSpace U]
    (K : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (N : ℤ)
    [K.IsStrictlyGE N] (hFlasque : ∀ j, (K.X j).IsFlasque)
    (f : singularCochainSheafComplexInt X ℚ ⟶ K) (n : ℤ)
    (x : RationalSingularCochainHypercohomology X n) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : G.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
    hypercohomologyAddEquivGlobalSections X K N hFlasque n (hypercohomologyMap X f n x) =
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n
        (rationalSingularCochainHypercohomologyAddEquivGlobalSections X n x) := by
  intro T G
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
  let eS := rationalSingularCochainHypercohomologyAddEquivGlobalSections X n
  let eK := hypercohomologyAddEquivGlobalSections X K N hFlasque n
  let evS := TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T S
  let hEvS := (HomologicalComplex.homologyMapIso evS n).addCommGroupIsoToAddEquiv
  let c := (homologyAddEquiv A₀ S n) (hEvS.symm (eS x))
  obtain ⟨z, hz⟩ := c.mk_surjective
  let a : ShiftedHom A S n := e.hom ≫ Cocycle.equivHomShift.symm z
  let b : ShiftedHom A K n := e.hom ≫ Cocycle.equivHomShift.symm (z.postcomp f)
  let zS : Hypercohomology X S n := Localization.SmallShiftedHom.mk W a
  let zK : Hypercohomology X K n := Localization.SmallShiftedHom.mk W b

  -- Compute both comparisons on a genuine cocycle in the constant-integer Hom complex.
  have hTargetOfResolution (I : CochainComplex (AnalyticAdditiveSheaf X) ℤ)
      [I.IsKInjective] (i : K ⟶ I) [QuasiIso i] [QuasiIso (Γ.map i)]
      (w : Cocycle A₀ K n) :
      hypercohomologyAddEquivGlobalSectionsOfResolution X K I i n
        (Localization.SmallShiftedHom.mk W
          (e.hom ≫ Cocycle.equivHomShift.symm w : ShiftedHom A K n)) = eval K w := by
    let a : ShiftedHom A K n := e.hom ≫ Cocycle.equivHomShift.symm w
    have hDerived :
        hypercohomologyAddEquivDerived X K n (Localization.SmallShiftedHom.mk W a) =
          a.map Q := Localization.SmallShiftedHom.equiv_mk W Q a
    have hClass :
        CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass A₀ I n
          (Q.map e.inv ≫ a.map Q ≫ (Q.map i)⟦n⟧') =
            CohomologyClass.mk (w.postcomp i) := by
      apply (CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass A₀ I n).symm.injective
      rw [AddEquiv.symm_apply_apply,
        CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk]
      exact hShift i w
    change hypercohomologyAddEquivGlobalSectionsOfResolution X K I i n
      (Localization.SmallShiftedHom.mk W a) = _
    rw [hypercohomologyAddEquivGlobalSectionsOfResolution.eq_def]
    simp only [AddEquiv.trans_apply, isoHomCongrAddEquiv_apply, Iso.refl_hom, Iso.refl_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Category.id_comp, Category.comp_id,
      CategoryTheory.asIso_hom, hDerived]
    change (asIso (HomologicalComplex.homologyMap (Γ.map i) n)).inv
        (HomologicalComplex.homologyMap
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T I).hom n
          ((homologyAddEquiv A₀ I n).symm
            (CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass A₀ I n
              (Q.map e.inv ≫ a.map Q ≫ (Q.map i)⟦n⟧')))) = _
    rw [hClass]
    exact hCancel i w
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
  have hS : eS zS = eval S z := by
    change rationalSingularCochainHypercohomologyAddEquivGlobalSections X n zS = _
    rw [rationalSingularCochainHypercohomologyAddEquivGlobalSections.eq_def]
    simp only [zS, a, hRationalOfResolution]
  have hK : eK zK = eval K (z.postcomp f) := by
    change hypercohomologyAddEquivGlobalSections X K N hFlasque n zK = _
    rw [hypercohomologyAddEquivGlobalSections.eq_def]
    simp only [zK, b, hTargetOfResolution]
  have hx : x = zS := by
    apply eS.injective
    rw [hS]
    change eS x = hEvS ((homologyAddEquiv A₀ S n).symm (CohomologyClass.mk z))
    simp only [hz, c, AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
  have ha : hypercohomologyAddEquivDerived X S n zS = a.map Q :=
    Localization.SmallShiftedHom.equiv_mk W Q a
  have hb : hypercohomologyAddEquivDerived X K n zK = b.map Q :=
    Localization.SmallShiftedHom.equiv_mk W Q b
  have hf : hypercohomologyMap X f n zS = zK := by
    apply (hypercohomologyAddEquivDerived X K n).injective
    rw [hypercohomologyAddEquivDerived_naturality, ha, hb]
    change a.map Q ≫ (Q.map f)⟦n⟧' = b.map Q
    dsimp only [a, b]
    rw [Cocycle.equivHomShift_symm_postcomp]
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc,
      Functor.commShiftIso_hom_naturality]
  change eK (hypercohomologyMap X f n x) = HomologicalComplex.homologyMap (Γ.map f) n (eS x)
  rw [hx, hf, hK, hS]
  exact hEvalPost f z

end HodgeAtoms.TwistInvariance

end
