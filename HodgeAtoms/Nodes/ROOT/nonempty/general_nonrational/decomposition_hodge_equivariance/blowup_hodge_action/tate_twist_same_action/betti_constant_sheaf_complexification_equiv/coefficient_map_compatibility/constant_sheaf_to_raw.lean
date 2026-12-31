module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularSheafComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.rational_singular_global_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.singular_hypercohomology_global_sections_naturality

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace HodgeAtoms.TwistInvariance

set_option maxRecDepth 4096 in
/-- The constant-sheaf comparisons to raw singular cohomology respect a map of resolutions. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.constant_sheaf_to_raw"]
theorem constantSheafToRawSingularCohomology_map
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [T2Space (ComplexPoint X)] [∀ U : Opens (ComplexPoint X), ParacompactSpace U]
    (n : ℕ) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let F := (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat)
      |>.mapHomologicalComplex (ComplexShape.up ℕ)
    ∀ (a : singularCochainPresheafComplex ℚ T ⟶ singularCochainPresheafComplex ℂ T),
      (constantsToSingularCochainComplexInt X ℚ ≫
        HomologicalComplex.extendMap (F.map a) ComplexShape.embeddingUpNat =
      fieldToComplexConstantSheafComplexInt ℚ X ≫ constantsToSingularCochainComplexInt X ℂ) →
      let aTop := (((evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
        (ComplexShape.up ℕ)).map a
      ∀ x : H^n(X; ℚ),
        ordinarySingularCohomologyEquivGlobalRaw ℂ T n
          (singularHeadComparison ℂ X n
            (hypercohomologyAddEquivConstantCohomology ℂ X n
              (fieldToComplexCohomology ℚ X n x))) =
          HomologicalComplex.homologyMap aTop n
            (ordinarySingularCohomologyEquivGlobalRaw ℚ T n
              (rationalCohomologyAddEquivSingularCohomology X n x)) := by
  dsimp only
  intro a ha x
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let E := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
  let F := presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  let : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  let aTop := (E.mapHomologicalComplex (ComplexShape.up ℕ)).map a
  let aSheaf := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map a
  let b := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map aSheaf
  let q := topOpenToGlobalSingularCochainSheafComplex ℚ T
  let c := topOpenToGlobalSingularCochainSheafComplex ℂ T
  let x₁ := fieldToComplexCohomology ℚ X n x
  let u := ordinarySingularCohomologyEquivGlobalRaw ℂ T n
    (singularHeadComparison ℂ X n
      (hypercohomologyAddEquivConstantCohomology ℂ X n x₁))
  let v := ordinarySingularCohomologyEquivGlobalRaw ℚ T n
    (rationalCohomologyAddEquivSingularCohomology X n x)
  have hSections : HomologicalComplex.homologyMap c n u =
      HomologicalComplex.homologyMap b n (HomologicalComplex.homologyMap q n v) := by
    let aInt := HomologicalComplex.extendMap aSheaf ComplexShape.embeddingUpNat
    let x₀ := (hypercohomologyAddEquivConstantCohomology ℚ X n).symm x
    have hAug :
        hypercohomologyMap X (constantsToSingularCochainComplexInt X ℂ) (n : ℤ) x₁ =
          hypercohomologyMap X aInt (n : ℤ)
            (rationalCohomologySingularCochainAddEquiv X n x) := by
      rw [rationalCohomologySingularCochainAddEquiv_apply]
      change hypercohomologyMap X (constantsToSingularCochainComplexInt X ℂ) (n : ℤ)
          (hypercohomologyMap X (fieldToComplexConstantSheafComplexInt ℚ X) (n : ℤ) x₀) =
        hypercohomologyMap X aInt (n : ℤ)
          (hypercohomologyMap X (constantsToSingularCochainComplexInt X ℚ) (n : ℤ) x₀)
      let f := fieldToComplexConstantSheafComplexInt ℚ X
      let qAug := constantsToSingularCochainComplexInt X ℚ
      let cAug := constantsToSingularCochainComplexInt X ℂ
      exact (hypercohomologyMap_comp_apply X f cAug (n : ℤ) x₀).symm.trans
        ((congrArg (fun g => hypercohomologyMap X g (n : ℤ) x₀) ha.symm).trans
          (hypercohomologyMap_comp_apply X qAug aInt (n : ℤ) x₀))
    have hFlasque : ∀ j, ((singularCochainSheafComplexInt X ℂ).X j).IsFlasque :=
      TopCat.Sheaf.extendNat_term_isFlasque (singularCochainSheafComplex ℂ T) (by
        intro m
        change (singularCochainSheaf ℂ T m).IsFlasque
        infer_instance)
    dsimp only [u]
    rw [singularHeadComparison_globalSections X n x₁,
      rationalCohomologyAddEquivSingularCohomology_globalSections X n x, hAug]
    let e := ComplexShape.embeddingUpNat
    let eQ := HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℚ T) e
    let eC := HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℂ T) e
    let bInt := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map aInt
    let eHQ := (globalSingularCochainSheafComplex ℚ T).extendHomologyIso e (j := n) rfl
    let eHC := (globalSingularCochainSheafComplex ℂ T).extendHomologyIso e (j := n) rfl
    let y := rationalSingularCochainHypercohomologyAddEquivGlobalSections X (n : ℤ)
      (rationalCohomologySingularCochainAddEquiv X n x)
    let transfer := fun z : (TopCat.Sheaf.globalSectionsComplexInt T
        (singularCochainSheafComplexInt X ℂ)).homology (n : ℤ) =>
      eHC.hom (HomologicalComplex.homologyMap eC.hom (n : ℤ) z)
    have hNatural := rationalSingularHypercohomology_globalSections_naturality
      X (singularCochainSheafComplexInt X ℂ) 0 hFlasque aInt (n : ℤ)
      (rationalCohomologySingularCochainAddEquiv X n x)
    refine (congrArg transfer hNatural).trans ?_
    change eHC.hom (HomologicalComplex.homologyMap eC.hom (n : ℤ)
        (HomologicalComplex.homologyMap bInt (n : ℤ) y)) =
      HomologicalComplex.homologyMap b n
        (eHQ.hom (HomologicalComplex.homologyMap eQ.hom (n : ℤ) y))
    have hMap : bInt ≫ eC.hom = eQ.hom ≫ HomologicalComplex.extendMap b e :=
      HomologicalComplex.mapExtendCanonicalIso_naturality G
        (singularCochainSheafComplex ℚ T) e aSheaf
    let H := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (n : ℤ)
    have hHom : H.map bInt ≫ H.map eC.hom =
        H.map eQ.hom ≫ H.map (HomologicalComplex.extendMap b e) :=
      (H.map_comp bInt eC.hom).symm.trans
        ((congrArg H.map hMap).trans (H.map_comp eQ.hom (HomologicalComplex.extendMap b e)))
    have hApply :
        HomologicalComplex.homologyMap eC.hom (n : ℤ)
            (HomologicalComplex.homologyMap bInt (n : ℤ) y) =
          HomologicalComplex.homologyMap (HomologicalComplex.extendMap b e) (n : ℤ)
            (HomologicalComplex.homologyMap eQ.hom (n : ℤ) y) :=
      ConcreteCategory.congr_hom hHom y
    exact (congrArg (fun z => eHC.hom z) hApply).trans
      (ConcreteCategory.congr_hom
        (HomologicalComplex.extendHomologyIso_hom_naturality b e (j := n) (hj' := rfl))
        (HomologicalComplex.homologyMap eQ.hom (n : ℤ) y))
  have hRaw : HomologicalComplex.homologyMap c n (HomologicalComplex.homologyMap aTop n v) =
      HomologicalComplex.homologyMap b n (HomologicalComplex.homologyMap q n v) := by
    have hSquare : aTop ≫ c = q ≫ b := by
      ext1 k
      let J := Opens.grothendieckTopology T
      have hUnit (R : Type) [CommRing R] :
          (topOpenToGlobalSingularCochainSheafComplex R T).f k =
            (CategoryTheory.toSheafify J (singularCochainPresheaf R T k)).app (.op ⊤) := by
        change (E.map ((singularCochainToPlusPresheafComplex R T).f k) ≫
            E.map ((singularCochainPlusToPlusPlusPresheafComplex R T).f k)) ≫
              E.map (plusPlusIsoSheafify J AddCommGrpCat
                (singularCochainPresheaf R T k)).hom = _
        let f₁ := (singularCochainToPlusPresheafComplex R T).f k
        let f₂ := (singularCochainPlusToPlusPlusPresheafComplex R T).f k
        let f₃ := (plusPlusIsoSheafify J AddCommGrpCat (singularCochainPresheaf R T k)).hom
        have hf : f₁ ≫ f₂ = J.toSheafify (singularCochainPresheaf R T k) :=
          singularCochainToPlusPlusPresheafComplex_f R T k
        calc
          (E.map f₁ ≫ E.map f₂) ≫ E.map f₃ = E.map (f₁ ≫ f₂) ≫ E.map f₃ :=
            congrArg (fun g => g ≫ E.map f₃) (E.map_comp f₁ f₂).symm
          _ = E.map ((f₁ ≫ f₂) ≫ f₃) := (E.map_comp (f₁ ≫ f₂) f₃).symm
          _ = _ := by
            rw [hf]
            exact congrArg E.map (toSheafify_plusPlusIsoSheafify_hom J AddCommGrpCat
              (singularCochainPresheaf R T k))
      change (a.f k).app (.op ⊤) ≫ c.f k = q.f k ≫ (F.map (a.f k)).hom.app (.op ⊤)
      rw [show q.f k = _ from hUnit ℚ, show c.f k = _ from hUnit ℂ]
      exact congrArg (fun f => f.app (.op ⊤))
        ((sheafificationAdjunction J AddCommGrpCat).unit.naturality (a.f k))
    let H := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n
    have h : H.map aTop ≫ H.map c = H.map q ≫ H.map b :=
      (H.map_comp aTop c).symm.trans ((congrArg H.map hSquare).trans (H.map_comp q b))
    exact ConcreteCategory.congr_hom h v
  let hQuasi : QuasiIso c := topOpenToGlobalSingularCochainSheafComplex_quasiIso_univ ℂ _
  let hIso : IsIso (HomologicalComplex.homologyMap c n) :=
    (quasiIsoAt_iff_isIso_homologyMap c n).mp (hQuasi.quasiIsoAt n)
  have hInj : Function.Injective (HomologicalComplex.homologyMap c n) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  change u = HomologicalComplex.homologyMap aTop n v
  apply hInj
  exact hSections.trans hRaw.symm

end HodgeAtoms.TwistInvariance

end
