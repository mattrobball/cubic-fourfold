module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.analytic_additive_sheaf_instances
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
import Other.AlgebraicGeometry.Cohomology.GlobalSections
import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology

public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open CochainComplex.HomComplex

attribute [local instance]
  HodgeAtoms.analyticAdditiveSheafHasDerivedCategory
  HodgeAtoms.analyticAdditiveSheafHasExt
  HodgeAtoms.analyticAdditiveSheafSmallShiftedHom

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Existence of the integral constant-coefficient comparison: hypercohomology of the
integer constant sheaf complex is additively equivalent to sheaf cohomology of the constant
integer sheaf, and the equivalence sends a class `α` to the Ext class obtained by
precomposing with the source comparison (the inverse small shifted morphism of
`constantIntegerSheafComplexIntIsoSingleULift`) and postcomposing with the target comparison
(the small shifted morphism of `constantIntegerSheafComplexIntIsoSingle` into the constant
integer single complex). -/
@[blueprint "integer_hypercohomology_equiv_constant_cohomology_exists"]
theorem integerHypercohomologyEquivConstantCohomology_exists
    (X : Over (AlgebraicGeometry.Spec ↧ℂ)) (k : ℕ) :
    ∃ e : Hypercohomology X (constantIntegerSheafComplexInt X) (k : ℤ) ≃+
        Sheaf.H.{0} ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℤ)) k,
      let integerConstantComparison :
          Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
            ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).obj
              ((constantSheaf (Opens.grothendieckTopology
                (TopCat.of (AlgebraicGeometry.ComplexPoint X))) AddCommGrpCat).obj
                (AddCommGrpCat.of (ULift ℤ))))
            (constantIntegerSheafComplexInt X) 0 :=
        Localization.SmallShiftedHom.mk₀Inv (W := analyticQuasiIsomorphisms X) (0 : ℤ) rfl
          (constantIntegerSheafComplexIntIsoSingleULift X).hom
          ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)
      let integerConstantFieldComparison :
          Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
            (constantIntegerSheafComplexInt X)
            (TopCat.Sheaf.integerConstantSingleComplex
              (TopCat.of (AlgebraicGeometry.ComplexPoint X))) 0 :=
        Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
          (constantIntegerSheafComplexIntIsoSingle X).hom
      ∀ α : Hypercohomology X (constantIntegerSheafComplexInt X) (k : ℤ),
        (e α).hom =
          Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
            (((integerConstantComparison).comp α (add_zero _)).comp
              (integerConstantFieldComparison) (zero_add _)) := by
  let integerConstantComparison :
      Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
        ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).obj
          ((constantSheaf (Opens.grothendieckTopology
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))) AddCommGrpCat).obj
            (AddCommGrpCat.of (ULift ℤ))))
        (constantIntegerSheafComplexInt X) 0 :=
    Localization.SmallShiftedHom.mk₀Inv (W := analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantIntegerSheafComplexIntIsoSingleULift X).hom
      ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)
  let integerConstantFieldComparison :
      Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
        (constantIntegerSheafComplexInt X)
        (TopCat.Sheaf.integerConstantSingleComplex
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))) 0 :=
    Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantIntegerSheafComplexIntIsoSingle X).hom
  refine ⟨{
    toEquiv :=
      (Localization.SmallShiftedHom.precompEquiv.{1} (W := analyticQuasiIsomorphisms X)
        (constantIntegerSheafComplexIntIsoSingleULift X).hom
        ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance) (a := (k : ℤ))).symm.trans
      (Localization.SmallShiftedHom.postcompEquiv.{1} (W := analyticQuasiIsomorphisms X)
        (constantIntegerSheafComplexIntIsoSingle X).hom
        ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance) (a := (k : ℤ))) |>.trans
        (Localization.SmallShiftedHom.chgUniv.{0, 1})
    map_add' := ?_ }, ?_⟩
  · intro α β
    apply Abelian.Ext.ext
    rw [Abelian.Ext.add_hom]
    show Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        (Localization.SmallShiftedHom.chgUniv.{0}
          (((integerConstantComparison).comp (α + β) _).comp
            (integerConstantFieldComparison) _)) =
      Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
          (Localization.SmallShiftedHom.chgUniv.{0}
            (((integerConstantComparison).comp α _).comp
              (integerConstantFieldComparison) _)) +
        Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
          (Localization.SmallShiftedHom.chgUniv.{0}
            (((integerConstantComparison).comp β _).comp
              (integerConstantFieldComparison) _))
    simp only [Localization.SmallShiftedHom.equiv_chgUniv,
      Localization.SmallShiftedHom.equiv_comp, hypercohomologyEquiv_add,
      ShiftedHom.add_comp, ShiftedHom.comp_add]
  · intro integerConstantComparison integerConstantFieldComparison α
    show Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        (Localization.SmallShiftedHom.chgUniv.{0}
          (((integerConstantComparison).comp α (add_zero _)).comp
            (integerConstantFieldComparison) (zero_add _))) = _
    exact Localization.SmallShiftedHom.equiv_chgUniv DerivedCategory.Q _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Naturality of the integral constant-coefficient comparison under maps to rational
coefficients: there is an additive equivalence from integral hypercohomology to integer
constant-sheaf cohomology (the one whose underlying Ext morphism is given by the source
and target comparisons of `integerHypercohomologyEquivConstantCohomology_exists`) such
that, for every map `f` from the constant integer sheaf to the constant rational sheaf,
the rational comparison applied after the hypercohomology map induced by the extended
single map of `f` equals the sheaf-cohomology map of `f` applied after the integral
comparison, and the inverse form of this identity holds. -/
@[blueprint "integer_hypercohomology_equiv_constant_cohomology_map_symm"]
theorem integerHypercohomologyEquivConstantCohomology_map_symm
    (X : Over (AlgebraicGeometry.Spec ↧ℂ)) (k : ℕ) :
    ∃ e : Hypercohomology X (constantIntegerSheafComplexInt X) (k : ℤ) ≃+
        Sheaf.H.{0} ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℤ)) k,
      (let integerConstantComparison :
          Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
            ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).obj
              ((constantSheaf (Opens.grothendieckTopology
                (TopCat.of (AlgebraicGeometry.ComplexPoint X))) AddCommGrpCat).obj
                (AddCommGrpCat.of (ULift ℤ))))
            (constantIntegerSheafComplexInt X) 0 :=
        Localization.SmallShiftedHom.mk₀Inv (W := analyticQuasiIsomorphisms X) (0 : ℤ) rfl
          (constantIntegerSheafComplexIntIsoSingleULift X).hom
          ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)
      let integerConstantFieldComparison :
          Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
            (constantIntegerSheafComplexInt X)
            (TopCat.Sheaf.integerConstantSingleComplex
              (TopCat.of (AlgebraicGeometry.ComplexPoint X))) 0 :=
        Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
          (constantIntegerSheafComplexIntIsoSingle X).hom
      ∀ α : Hypercohomology X (constantIntegerSheafComplexInt X) (k : ℤ),
        (e α).hom =
          Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
            (((integerConstantComparison).comp α (add_zero _)).comp
              (integerConstantFieldComparison) (zero_add _))) ∧
      (∀ (f : ((TopCat.Sheaf.constantFunctor
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℤ)) ⟶
          ((TopCat.Sheaf.constantFunctor
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℚ)))
        (α : Hypercohomology X (constantIntegerSheafComplexInt X) (k : ℤ)),
        hypercohomologyAddEquivConstantCohomology ℚ X k
          (hypercohomologyMap X (HomologicalComplex.extendMap
            ((CochainComplex.single₀ (AnalyticAdditiveSheaf X)).map f)
              ComplexShape.embeddingUpNat) (k : ℤ) α) =
        Sheaf.H.map.{0} f k (e α)) ∧
      (∀ (f : ((TopCat.Sheaf.constantFunctor
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℤ)) ⟶
          ((TopCat.Sheaf.constantFunctor
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℚ)))
        (β : Sheaf.H.{0} ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℤ)) k),
        (hypercohomologyAddEquivConstantCohomology ℚ X k).symm (Sheaf.H.map.{0} f k β) =
          hypercohomologyMap X (HomologicalComplex.extendMap
            ((CochainComplex.single₀ (AnalyticAdditiveSheaf X)).map f)
              ComplexShape.embeddingUpNat) (k : ℤ) (e.symm β)) := by
  obtain ⟨e, he⟩ := integerHypercohomologyEquivConstantCohomology_exists X k
  let integerConstantComparison :
      Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
        ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).obj
          ((constantSheaf (Opens.grothendieckTopology
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))) AddCommGrpCat).obj
            (AddCommGrpCat.of (ULift ℤ))))
        (constantIntegerSheafComplexInt X) 0 :=
    Localization.SmallShiftedHom.mk₀Inv (W := analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantIntegerSheafComplexIntIsoSingleULift X).hom
      ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)
  let integerConstantFieldComparison :
      Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
        (constantIntegerSheafComplexInt X)
        (TopCat.Sheaf.integerConstantSingleComplex
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))) 0 :=
    Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantIntegerSheafComplexIntIsoSingle X).hom
  let rationalConstantFieldComparison :
      Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
        (constantFieldSheafComplexInt ℚ X)
        ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).obj
          ((TopCat.Sheaf.constantFunctor
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj
            (AddCommGrpCat.of ℚ))) 0 :=
    Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
      (constantFieldSheafComplexIntIsoSingle ℚ X).hom
  have he' : ∀ α : Hypercohomology X (constantIntegerSheafComplexInt X) (k : ℤ),
      (e α).hom =
        Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
          (((integerConstantComparison).comp α (add_zero _)).comp
            integerConstantFieldComparison (zero_add _)) := he
  have rational_hom : ∀ γ : Hypercohomology X (constantFieldSheafComplexInt ℚ X) (k : ℤ),
      (hypercohomologyAddEquivConstantCohomology ℚ X k γ).hom =
        Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
          (((integerConstantComparison).comp γ (add_zero _)).comp
            rationalConstantFieldComparison (zero_add _)) := by
    intro γ
    show Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        (Localization.SmallShiftedHom.chgUniv.{0}
          (((integerConstantComparison).comp γ (add_zero _)).comp
            rationalConstantFieldComparison (zero_add _))) = _
    exact Localization.SmallShiftedHom.equiv_chgUniv DerivedCategory.Q _
  have comp_comp_mk₀ : ∀ {L M : CochainComplex (AnalyticAdditiveSheaf X) ℤ} (n : ℤ)
      (β : Localization.SmallShiftedHom.{1} (analyticQuasiIsomorphisms X)
        (constantIntegerSheafComplexInt X) L n) (h : L ⟶ M),
      ((integerConstantComparison).comp β (add_zero n)).comp
        (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl h)
          (zero_add n) =
      (integerConstantComparison).comp
        (β.comp (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl h)
          (zero_add n)) (add_zero n) := by
    intro L M n β h
    exact Localization.SmallShiftedHom.comp_assoc (analyticQuasiIsomorphisms X) _ β _
      (add_zero n) (zero_add n) (by simp)
  have map_identity : ∀ (f : ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℤ)) ⟶
        ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj (AddCommGrpCat.of ℚ)))
      (α : Hypercohomology X (constantIntegerSheafComplexInt X) (k : ℤ)),
      hypercohomologyAddEquivConstantCohomology ℚ X k
        (hypercohomologyMap X (HomologicalComplex.extendMap
          ((CochainComplex.single₀ (AnalyticAdditiveSheaf X)).map f)
            ComplexShape.embeddingUpNat) (k : ℤ) α) =
      Sheaf.H.map.{0} f k (e α) := by
    intro f α
    have h : ((integerConstantComparison).comp (hypercohomologyMap X (HomologicalComplex.extendMap
          ((CochainComplex.single₀ (AnalyticAdditiveSheaf X)).map f)
            ComplexShape.embeddingUpNat) (k : ℤ) α) (add_zero _)).comp
        rationalConstantFieldComparison (zero_add _) =
      (((integerConstantComparison).comp α (add_zero _)).comp
        integerConstantFieldComparison (zero_add _)).comp
        (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) (0 : ℤ) rfl
          ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map f)) (zero_add _) := by
      refine (comp_comp_mk₀ _ _ _).trans (Eq.trans ?_
        ((congrArg (fun γ => γ.comp (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X)
          (0 : ℤ) rfl ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map f))
          (zero_add _)) (comp_comp_mk₀ _ α _)).trans
            (comp_comp_mk₀ _ _ _)).symm)
      congr 1
      change hypercohomologyMap X _ (k : ℤ) (hypercohomologyMap X _ (k : ℤ) α) =
        hypercohomologyMap X _ (k : ℤ) (hypercohomologyMap X _ (k : ℤ) α)
      rw [← hypercohomologyMap_comp_apply, ← hypercohomologyMap_comp_apply]
      exact congrArg (fun g => hypercohomologyMap X g (k : ℤ) α)
        (HomologicalComplex.extendSingleIso_hom_naturality ComplexShape.embeddingUpNat f 0 0 rfl)
    apply Abelian.Ext.ext
    rw [Sheaf.H.map_apply.{0}, Abelian.Ext.comp_hom, rational_hom, he', Abelian.Ext.mk₀_hom]
    change Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q _ =
      (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q _).comp
        (ShiftedHom.mk₀ (0 : ℤ) rfl
          (DerivedCategory.Q.map ((CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) 0).map f)))
        (zero_add _)
    have h' := congrArg (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X)
      DerivedCategory.Q) h
    simp only [Localization.SmallShiftedHom.equiv_comp,
      Localization.SmallShiftedHom.equiv_mk₀] at h' ⊢
    exact h'
  refine ⟨e, he, map_identity, ?_⟩
  intro f β
  apply (hypercohomologyAddEquivConstantCohomology ℚ X k).injective
  rw [AddEquiv.apply_symm_apply, map_identity, AddEquiv.apply_symm_apply]
