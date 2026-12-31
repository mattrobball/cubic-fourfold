module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SupportedInjectiveModel

import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.Filtration
import TauCeti.Algebra.Homology.Embedding.StupidTrunc

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance 2000] AlgebraicGeometry.ComplexPoint.complexHasExt

/-- For a field `K` embedded in `ℂ`, the degree-zero projection kills the first Hodge filtration
on images of `K`-constant-sheaf classes. -/
@[blueprint "hodge_filtration_zero_form_vanishing"]
theorem hodgeFiltration_zeroForm_vanishing
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (K : Type) [Field K] [Algebra K ℂ] (k : ℕ)
    (q : Sheaf.H.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj
      (AddCommGrpCat.of K)) k)
    (hq : fieldToDeRhamCohomologyLinear K Y k q ∈ hodgeFiltrationComplexSubmodule Y 1 k) :
    Sheaf.H.map.{0}
      (fieldToComplexConstantSheaf K Y ≫ constantsToHolomorphicDeRhamZeroSheaf Y d)
      k q = (0 : Sheaf.H.{0} (holomorphicDeRhamSheaf Y d 0) k) := by
  have hd := SmoothOfRelativeDimension.dim_eq Y.hom d
  subst d
  let A := holomorphicDeRhamSheaf Y (TopologicalSpace.dim Y.left) 0
  let S := CochainComplex.singleFunctor (AnalyticAdditiveSheaf Y) (0 : ℤ)
  let f := fieldToComplexConstantSheaf K Y ≫
    constantsToHolomorphicDeRhamZeroSheaf Y (TopologicalSpace.dim Y.left)
  let e := constantFieldSheafComplexIntIsoSingle K Y
  let u := fieldToHolomorphicDeRhamComplexInt K Y
  let i := hodgeFilteredDeRhamInclusion Y 1
  -- Project to form degree zero before extending the complex by zero.
  let D := holomorphicDeRhamComplex Y (TopologicalSpace.dim Y.left)
  let p : D ⟶ (CochainComplex.single₀ _).obj A :=
    (CochainComplex.toSingle₀Equiv D A).symm (𝟙 A)
  let π : holomorphicDeRhamComplexInt Y ⟶ S.obj A :=
    HomologicalComplex.extendMap p ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat A 0 0 rfl).hom
  have hi : i ≫ π = 0 := by
    apply HomologicalComplex.hom_ext
    intro j
    by_cases hj : j = 0
    · subst j
      exact (CochainComplex.isZero_stupidTrunc_embeddingUpIntGE_X
        (holomorphicDeRhamComplexInt Y) 1 (i := 0) (by decide)).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℤ) 0 A j hj).eq_of_tgt _ _
  have hu : u ≫ π = e.hom ≫ S.map f := by
    let g := (CochainComplex.single₀ (AnalyticAdditiveSheaf Y)).map
      (fieldToComplexConstantSheaf K Y)
    let c := constantsToHolomorphicDeRhamComplex Y (TopologicalSpace.dim Y.left)
    have hc : c.f 0 = constantsToHolomorphicDeRhamZeroSheaf Y
        (TopologicalSpace.dim Y.left) :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := D) _
        (by rw [holomorphicDeRhamComplex_d]
            exact constantsToHolomorphicDeRhamZeroSheaf_comp_differential _ _)
    have hp : p.f 0 = 𝟙 A := CochainComplex.toSingle₀Equiv_symm_apply_f_zero (C := D) _
    have hgc : (g ≫ c) ≫ p = (CochainComplex.single₀ _).map f := by
      have hg : g.f 0 = fieldToComplexConstantSheaf K Y :=
        CochainComplex.single₀_map_f_zero (fieldToComplexConstantSheaf K Y)
      apply (CochainComplex.toSingle₀Equiv _ A).injective
      rw [CochainComplex.toSingle₀Equiv_apply, CochainComplex.toSingle₀Equiv_apply,
        HomologicalComplex.comp_f, HomologicalComplex.comp_f, hg, hc, hp,
        CochainComplex.single₀_map_f_zero f]
      exact Category.comp_id f
    have h := congrArg (fun v => HomologicalComplex.extendMap v ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat A 0 0 rfl).hom) hgc
    rw [HomologicalComplex.extendMap_comp, HomologicalComplex.extendMap_comp,
      Category.assoc (HomologicalComplex.extendMap g _ ≫ HomologicalComplex.extendMap c _)] at h
    exact h.trans (HomologicalComplex.extendSingleIso_hom_naturality
      ComplexShape.embeddingUpNat f 0 0 rfl)
  -- Functoriality kills the image of the filtered representative.
  let E := hypercohomologyAddEquivConstantCohomology K Y k
  let a := E.symm q
  obtain ⟨b, hb⟩ := hq
  have hb' : hypercohomologyMap Y i k b = hypercohomologyMap Y u k a := hb
  have hz : hypercohomologyMap Y (S.map f) k (hypercohomologyMap Y e.hom k a) = 0 := by
    rw [← hypercohomologyMap_comp_apply, ← hu, hypercohomologyMap_comp_apply,
      ← hb', ← hypercohomologyMap_comp_apply, hi, hypercohomologyMap_zero]
    exact AddMonoidHom.zero_apply _
  -- Compare in the derived category. The target is an arbitrary degree-zero sheaf.
  let : HasDerivedCategory (AnalyticAdditiveSheaf Y) :=
    HasDerivedCategory.standard (AnalyticAdditiveSheaf Y)
  let : HasDerivedCategory (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))
        AddCommGrpCat.{0}) := HasDerivedCategory.standard _
  let src := Localization.SmallShiftedHom.mk₀Inv.{1} (W := analyticQuasiIsomorphisms Y)
    (0 : ℤ) rfl (constantIntegerSheafComplexIntIsoSingleULift Y).hom
    ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)
  let t := Localization.SmallShiftedHom.mk₀.{1} (analyticQuasiIsomorphisms Y)
    (0 : ℤ) rfl e.hom
  let m := Localization.SmallShiftedHom.mk₀.{1} (analyticQuasiIsomorphisms Y)
    (0 : ℤ) rfl (S.map f)
  have he : (E a).hom = Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms Y) DerivedCategory.Q
      ((src.comp a (add_zero _)).comp t (zero_add _)) :=
    Localization.SmallShiftedHom.equiv_chgUniv.{0} DerivedCategory.Q
      ((src.comp a (add_zero _)).comp t (zero_add _))
  have hzero : Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms Y) DerivedCategory.Q
      ((a.comp t (zero_add _)).comp m (zero_add _)) = 0 :=
    (congrArg (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms Y) DerivedCategory.Q) hz).trans
      (hypercohomologyEquiv_zero Y (S.obj A) k)
  have hq' : E a = q := E.apply_symm_apply q
  rw [← hq']
  apply Abelian.Ext.ext
  rw [Sheaf.H.map_apply, Abelian.Ext.comp_hom, he, Abelian.Ext.mk₀_hom, Abelian.Ext.zero_hom]
  have hassoc := Localization.SmallShiftedHom.comp_assoc (analyticQuasiIsomorphisms Y) src a t (add_zero _)
    (zero_add _) (show 0 + (k : ℤ) + 0 = k by simp)
  have hassoc' := Localization.SmallShiftedHom.comp_assoc (analyticQuasiIsomorphisms Y) src
    (a.comp t (zero_add _)) m (add_zero _) (zero_add _)
    (show 0 + (k : ℤ) + 0 = k by simp)
  have h := congrArg (Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms Y) DerivedCategory.Q) hassoc'
  simp only [Localization.SmallShiftedHom.equiv_comp] at h hzero
  rw [hzero, ShiftedHom.comp_zero] at h
  have hm : Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms Y)
      DerivedCategory.Q m = ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map (S.map f)) :=
    Localization.SmallShiftedHom.equiv_mk₀.{1} (analyticQuasiIsomorphisms Y)
      DerivedCategory.Q (0 : ℤ) rfl (S.map f)
  rw [hm] at h
  rw [hassoc]
  simp only [Localization.SmallShiftedHom.equiv_comp]
  exact h

end HodgeAtoms
