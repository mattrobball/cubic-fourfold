module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
import Other.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison

import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison_map_smul.raw_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison_map_smul.scalar_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison_map_smul.sections_endomorphism

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace HodgeAtoms.TwistInvariance

set_option maxRecDepth 4096 in
/-- The head comparison is compatible with complex scalar multiplication. -/
@[blueprint "HodgeAtoms.TwistInvariance.singularHeadComparison_map_smul"]
theorem singularHeadComparison_map_smul
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (z : ℂ) (x : H^n(X; ℂ)) :
    singularHeadComparison ℂ X n (z • x) =
      z • singularHeadComparison ℂ X n x := by
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let : T2Space (ComplexPoint X) := IsProjective.complexPoint_t2Space
  let : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := ComplexPoint.openParacompactSpace X
  let q := topOpenToGlobalSingularCochainSheafComplex ℂ T
  let hQuasi : QuasiIso q := topOpenToGlobalSingularCochainSheafComplex_quasiIso_univ ℂ T
  let : IsIso (HomologicalComplex.homologyMap q n) :=
    (quasiIsoAt_iff_isIso_homologyMap q n).mp (hQuasi.quasiIsoAt n)
  have hInj : Function.Injective (HomologicalComplex.homologyMap q n) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  let eRaw := ordinarySingularCohomologyEquivGlobalRaw ℂ T n
  apply eRaw.injective
  apply hInj
  obtain ⟨a, ha, hAug⟩ := exists_singularCochainPresheafScalar X z
  have hScalar := ordinarySingularCohomologyEquivGlobalRaw_smul T n z a ha
    (singularHeadComparison ℂ X n x)
  change _ = HomologicalComplex.homologyMap q n
    (ordinarySingularCohomologyEquivGlobalRaw ℂ T n (z • singularHeadComparison ℂ X n x))
  rw [hScalar]
  let J := Opens.grothendieckTopology T
  let F := presheafToSheaf J AddCommGrpCat
  let E := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  let : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  let aTop := (E.mapHomologicalComplex (ComplexShape.up ℕ)).map a
  let aSheaf := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map a
  let b := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map aSheaf
  have hSquare : aTop ≫ q = q ≫ b := by
    ext1 k
    have hUnit : q.f k = (toSheafify J (singularCochainPresheaf ℂ T k)).app (.op ⊤) :=
      topOpenToGlobalSingularCochainSheafComplex_f ℂ (X := T) k
    change (a.f k).app (.op ⊤) ≫ q.f k = q.f k ≫ (F.map (a.f k)).hom.app (.op ⊤)
    rw [hUnit]
    exact congrArg (fun f => f.app (.op ⊤))
      ((sheafificationAdjunction J AddCommGrpCat).unit.naturality (a.f k))
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n
  have hRaw : H.map aTop ≫ H.map q = H.map q ≫ H.map b :=
    (H.map_comp aTop q).symm.trans ((congrArg H.map hSquare).trans (H.map_comp q b))
  change H.map q (eRaw (singularHeadComparison ℂ X n (z • x))) =
    H.map q (H.map aTop (eRaw (singularHeadComparison ℂ X n x)))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom hRaw
    (eRaw (singularHeadComparison ℂ X n x))).symm
  let S := singularCochainSheafComplex ℂ T
  let SInt := singularCochainSheafComplexInt X ℂ
  let aInt := HomologicalComplex.extendMap aSheaf ComplexShape.embeddingUpNat
  let bInt := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map aInt
  let u := hypercohomologyAddEquivConstantCohomology ℂ X n
  let y := u.symm x
  let y' := u.symm (z • x)
  let aug := constantsToSingularCochainComplexInt X ℂ
  have hy : y' = hypercohomologyMap X (fieldScalarComplex ℂ X z) (n : ℤ) y :=
    hypercohomologyAddEquivConstantCohomology_symm_smul ℂ X n z x
  have hAugmented : hypercohomologyMap X aug (n : ℤ) y' =
      hypercohomologyMap X aInt (n : ℤ) (hypercohomologyMap X aug (n : ℤ) y) := by
    let f := fieldScalarComplex ℂ X z
    exact (congrArg (hypercohomologyMap X aug (n : ℤ)) hy).trans
      ((hypercohomologyMap_comp_apply X f aug (n : ℤ) y).symm.trans
        ((congrArg (fun g => hypercohomologyMap X g (n : ℤ) y) hAug).trans
          (hypercohomologyMap_comp_apply X aug aInt (n : ℤ) y)))
  have hFlasque : ∀ j, (SInt.X j).IsFlasque :=
    TopCat.Sheaf.extendNat_term_isFlasque S (by
      intro m
      change (singularCochainSheaf ℂ T m).IsFlasque
      infer_instance)
  let e := ComplexShape.embeddingUpNat
  let eC := HomologicalComplex.mapExtendCanonicalIso G S e
  let K := globalSingularCochainSheafComplex ℂ T
  let eH := K.extendHomologyIso e (j := n) rfl
  let v := hypercohomologyAddEquivGlobalSections X SInt 0 hFlasque (n : ℤ)
  let w := hypercohomologyMap X aug (n : ℤ) y
  have hCompare (α : H^n(X; ℂ)) :
      H.map q (eRaw (singularHeadComparison ℂ X n α)) =
        eH.hom (HomologicalComplex.homologyMap eC.hom (n : ℤ)
          (v (hypercohomologyMap X aug (n : ℤ) (u.symm α)))) := by
    exact (congrArg (fun β => H.map q (eRaw (singularHeadComparison ℂ X n β)))
      (u.apply_symm_apply α)).symm.trans
        (singularHeadComparison_globalSections X n (u.symm α))
  change H.map q (eRaw (singularHeadComparison ℂ X n (z • x))) =
    H.map b (H.map q (eRaw (singularHeadComparison ℂ X n x)))
  rw [hCompare (z • x), hCompare x]
  change eH.hom (HomologicalComplex.homologyMap eC.hom (n : ℤ)
    (v (hypercohomologyMap X aug (n : ℤ) y'))) =
      H.map b (eH.hom (HomologicalComplex.homologyMap eC.hom (n : ℤ) (v w)))
  rw [hAugmented]
  have hNatural : v (hypercohomologyMap X aInt (n : ℤ) w) =
      HomologicalComplex.homologyMap bInt (n : ℤ) (v w) :=
    complexSingularHypercohomology_globalSections_endomorphism X SInt SInt 0 0
      hFlasque hFlasque aInt (n : ℤ) w
  rw [hNatural]
  have hMap : bInt ≫ eC.hom = eC.hom ≫ HomologicalComplex.extendMap b e :=
    HomologicalComplex.mapExtendCanonicalIso_naturality G S e aSheaf
  let HInt := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (n : ℤ)
  have hHom : HInt.map bInt ≫ HInt.map eC.hom =
      HInt.map eC.hom ≫ HInt.map (HomologicalComplex.extendMap b e) :=
    (HInt.map_comp bInt eC.hom).symm.trans ((congrArg HInt.map hMap).trans
      (HInt.map_comp eC.hom (HomologicalComplex.extendMap b e)))
  exact (congrArg eH.hom (ConcreteCategory.congr_hom hHom (v w))).trans
    (ConcreteCategory.congr_hom
      (HomologicalComplex.extendHomologyIso_hom_naturality b e (j := n) (hj' := rfl))
      (HomologicalComplex.homologyMap eC.hom (n : ℤ) (v w)))

end HodgeAtoms.TwistInvariance

end
