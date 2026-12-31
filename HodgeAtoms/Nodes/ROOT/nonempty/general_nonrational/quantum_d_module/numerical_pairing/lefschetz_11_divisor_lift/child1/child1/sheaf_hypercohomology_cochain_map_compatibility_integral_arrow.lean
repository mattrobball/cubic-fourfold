module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.analytic_additive_sheaf_instances
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integer_hypercohomology_equiv_constant_cohomology_exists
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure

public noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open CochainComplex.HomComplex

attribute [local instance]
  HodgeAtoms.analyticAdditiveSheafHasDerivedCategory
  HodgeAtoms.analyticAdditiveSheafHasExt
  HodgeAtoms.analyticAdditiveSheafSmallShiftedHom

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For an arbitrary degree-`k` class of the constant integer sheaf, the inverse
integral-to-rational constant comparison is hypercohomology of the extended single map
applied to one class `ξ`, and the derived arrow of the class, postcomposed with the
shifted constant-to-singular augmentation, is the ULift single followed by the inverse
single identification and the derived arrow of the image of `ξ`. -/
@[blueprint "sheaf_hypercohomology_cochain_map_compatibility_integral_arrow"]
theorem sheafHypercohomologyCochainMapCompatibility_integralArrow
    (X : Over (AlgebraicGeometry.Spec ↧ℂ)) (k : ℕ)
    (β : Sheaf.H.{0}
      ((TopCat.Sheaf.constantFunctor (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj
        (AddCommGrpCat.of ℤ)) k) :
    ∃ ξ : Hypercohomology X (constantIntegerSheafComplexInt X) (k : ℤ),
      (∀ (f :
          ((TopCat.Sheaf.constantFunctor
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℤ)) ⟶
          ((TopCat.Sheaf.constantFunctor
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℚ))),
        (hypercohomologyAddEquivConstantCohomology ℚ X k).symm (Sheaf.H.map.{0} f k β) =
          hypercohomologyMap X (HomologicalComplex.extendMap
            ((CochainComplex.single₀ (AnalyticAdditiveSheaf X)).map f)
              ComplexShape.embeddingUpNat) (k : ℤ) ξ) ∧
      let m : ℤ := k
      let C := AnalyticAdditiveSheaf X
      let Q := DerivedCategory.Q (C := C)
      let u := constantIntegerSheafComplexIntIsoSingle X
      let a := constantsToSingularCochainComplexInt X ℤ
      let ε := u.inv ≫ a
      let S := singularCochainSheafComplexInt X ℤ
      let T := TopCat.of (AlgebraicGeometry.ComplexPoint X)
      let ι := (TopCat.Sheaf.constantFunctor T).map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
      let p := Q.map ((CochainComplex.singleFunctor C 0).map ι)
      β.hom ≫ (Q.map ε)⟦m⟧' =
        p ≫ Q.map u.inv ≫
          hypercohomologyAddEquivDerived X S m (hypercohomologyMap X a m ξ) := by
  obtain ⟨e, he, -, hinv⟩ := integerHypercohomologyEquivConstantCohomology_map_symm X k
  refine ⟨e.symm β, ?_, ?_⟩
  · intro f
    exact hinv f β
  · extract_lets m C Q u a ε S T ι p
    let W := analyticQuasiIsomorphisms X
    let uLift := constantIntegerSheafComplexIntIsoSingleULift X
    let hf : W uLift.hom := (HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance
    have hξ : e (e.symm β) = β := e.apply_symm_apply β
    have hhe := he (e.symm β)
    rw [hξ] at hhe
    simp only [Localization.SmallShiftedHom.equiv_comp,
      Localization.SmallShiftedHom.equiv_mk₀Inv, Localization.SmallShiftedHom.equiv_mk₀,
      ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at hhe
    have hder : Localization.SmallShiftedHom.equiv W Q (e.symm β) =
        hypercohomologyAddEquivDerived X (constantIntegerSheafComplexInt X) m (e.symm β) :=
      rfl
    have hhom : uLift.hom =
        u.hom ≫ (CochainComplex.singleFunctor C 0).map
          ((TopCat.Sheaf.constantFunctor T).map
            (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv) :=
      rfl
    have hfac : u.inv ≫ uLift.hom =
        (CochainComplex.singleFunctor C 0).map
          ((TopCat.Sheaf.constantFunctor T).map
            (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv) := by
      rw [hhom, Iso.inv_hom_id_assoc]
    have hsrc : (Localization.isoOfHom Q W uLift.hom hf).inv = p ≫ Q.map u.inv := by
      refine (cancel_mono (Q.map uLift.hom)).mp ?_
      rw [Localization.isoOfHom_inv_hom_id]
      rw [Category.assoc, ← Functor.map_comp, hfac]
      have hinv : (CochainComplex.singleFunctor C 0).map
          ((TopCat.Sheaf.constantFunctor T).map
            (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv) =
          inv ((CochainComplex.singleFunctor C 0).map ι) := by
        dsimp only [ι]
        refine IsIso.eq_inv_of_hom_inv_id ?_
        rw [← Functor.map_comp, ← Functor.map_comp]
        simp only [Iso.hom_inv_id]
        rw [CategoryTheory.Functor.map_id (TopCat.Sheaf.constantFunctor T),
          CategoryTheory.Functor.map_id (CochainComplex.singleFunctor C 0)]
      rw [hinv, ← Functor.map_inv]
      simp [p, IsIso.hom_inv_id]
    have hε : (Q.map u.hom)⟦m⟧' ≫ (Q.map ε)⟦m⟧' = (Q.map a)⟦m⟧' := by
      have hcomp : u.hom ≫ ε = a := by
        rw [show ε = u.inv ≫ a from rfl]
        exact u.hom_inv_id_assoc a
      rw [← (shiftFunctor (DerivedCategory C) m).map_comp, ← Functor.map_comp, hcomp]
    have hnat := hypercohomologyAddEquivDerived_naturality (X := X) a m (e.symm β)
    rw [hhe, Category.assoc, hε, Category.assoc, hder, hnat, hsrc, Category.assoc]
    rfl
