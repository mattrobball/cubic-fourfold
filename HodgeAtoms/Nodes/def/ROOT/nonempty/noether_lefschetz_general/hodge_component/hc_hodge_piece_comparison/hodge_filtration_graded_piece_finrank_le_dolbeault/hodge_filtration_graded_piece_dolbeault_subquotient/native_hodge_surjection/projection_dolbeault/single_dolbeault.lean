module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.augmentation_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_canonical_isomorphism_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism.api
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import TauCeti.Algebra.Homology.Embedding.Extend
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections
import TauCeti.CategoryTheory.Sites.GlobalSections

public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

private theorem singleHypercohomologyComparison
    (X : Over (Spec (CommRingCat.of ℂ))) (F : AnalyticAdditiveSheaf X)
    (a n : ℤ) (b : ℕ) (hn : n = a + b) :
    ∃ e : Hypercohomology X ((CochainComplex.singleFunctor _ a).obj F) n ≃+ Sheaf.H.{0} F b,
      ∀ (f : F ⟶ F) x, e (hypercohomologyMap X ((CochainComplex.singleFunctor _ a).map f) n x) =
        Sheaf.H.map.{0} f b (e x) := by
  let : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
  let S := DerivedCategory.singleFunctors (AnalyticAdditiveSheaf X)
  let t := S.shiftIso n (-(b : ℤ)) a (by omega) ≪≫
    (S.shiftIso (b : ℤ) (-(b : ℤ)) 0 (by omega)).symm
  let K := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) a).obj F
  let E : Hypercohomology X K n ≃+
      (DerivedCategory.Q.obj (constantIntegerSheafComplexInt X) ⟶
        (DerivedCategory.Q.obj K)⟦n⟧) :=
    { toEquiv := Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
      map_add' := hypercohomologyEquiv_add X K n }
  let i := DerivedCategory.Q.mapIso (constantIntegerSheafComplexIntIsoSingleULift X)
  let j := t.app F
  let T : Hypercohomology X K n ≃+ Sheaf.H.{0} F b :=
    (E.trans { toEquiv := Iso.homCongr i j
               map_add' := fun x y => by
                 change i.inv ≫ (x + y) ≫ j.hom =
                   (i.inv ≫ x ≫ j.hom) + (i.inv ≫ y ≫ j.hom)
                 rw [Preadditive.add_comp, Preadditive.comp_add] }).trans
      Abelian.Ext.homAddEquiv.symm
  have hT (x) : (T x).hom = i.inv ≫ E x ≫ j.hom := by
    change Abelian.Ext.homAddEquiv (Abelian.Ext.homAddEquiv.symm _) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  refine ⟨T, ?_⟩
  intro f x
  let g := (CochainComplex.singleFunctor (AnalyticAdditiveSheaf X) a).map f
  have hE : E (hypercohomologyMap X g n x) = E x ≫ (DerivedCategory.Q.map g)⟦n⟧' := by
    show Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
      (x.comp (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) 0 rfl g)
        (zero_add n)) = _
    rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀,
      ShiftedHom.comp_mk₀]
    rfl
  have hj : (DerivedCategory.Q.map g)⟦n⟧' ≫ j.hom =
      j.hom ≫ ((DerivedCategory.singleFunctor _ 0).map f)⟦(b : ℤ)⟧' :=
    t.hom.naturality f
  apply Abelian.Ext.ext
  rw [Sheaf.H.map_apply, Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀,
    hT, hT, hE, Category.assoc, hj, Category.assoc, Category.assoc]

private theorem derivedSectionsComparison
    (X : TopCat.{0}) (b : ℕ)
    (F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (i : F ≅ G) :
    let R := (Sheaf.Γ (Opens.grothendieckTopology X)
      AddCommGrpCat.{0}).rightDerived b
    ∃ e : (Sheaf.functorH.{0,0} (Opens.grothendieckTopology X) b).obj F ≃+ R.obj G,
      ∀ (f : F ⟶ F) (g : G ⟶ G), f ≫ i.hom = i.hom ≫ g →
        ∀ x, e (((Sheaf.functorH.{0,0} (Opens.grothendieckTopology X) b).map f).hom x) = (R.map g).hom (e x) := by
  intro R
  obtain ⟨u, -⟩ := sheaf_cohomology_derived_sections X
  let H := Sheaf.functorH.{0,0} (Opens.grothendieckTopology X) b
  let v : H.obj F ≅ R.obj G := (u b).app F ≪≫ R.mapIso i
  refine ⟨v.addCommGroupIsoToAddEquiv, ?_⟩
  intro f g h x
  have hn : H.map f ≫ v.hom = v.hom ≫ R.map g := by
    change H.map f ≫ (u b).hom.app F ≫ R.map i.hom =
      ((u b).hom.app F ≫ R.map i.hom) ≫ R.map g
    rw [← Category.assoc, show H.map f ≫ (u b).hom.app F = (u b).hom.app F ≫ R.map f from
      (u b).hom.naturality f, Category.assoc, Category.assoc]
    exact whisker_eq _ ((R.map_comp f i.hom).symm.trans
      ((congrArg R.map h).trans (R.map_comp i.hom g)))
  exact ConcreteCategory.congr_hom hn x

private theorem holomorphicFormsScalarComparison
    (X : Over (Spec (CommRingCat.of ℂ))) (d a : ℕ) [SmoothOfRelativeDimension d X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let Y := ComplexPoint X
    let Ω := holomorphicFormSheaf d a Y
    let F := (SheafOfModules.toSheaf _).obj Ω
    let R := (sheafCompose (Opens.grothendieckTopology (TopCat.of Y)) (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)
    let iTop : ∀ U : (Opens (TopCat.of Y))ᵒᵖ, op (⊤ : Opens (TopCat.of Y)) ⟶ U :=
      fun U => (homOfLE le_top : unop U ⟶ (⊤ : Opens (TopCat.of Y))).op
    ∃ i : holomorphicDeRhamSheaf X d a ≅ F, ∀ c : ℂ,
      (scalarHolomorphicDeRhamComplex X d c).f a ≫ i.hom = i.hom ≫
        scalarSheafEndomorphism (TopCat.of Y) R (op ⊤) iTop
          (algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj
            (op (⊤ : Opens Y)))) Ω c := by
  intro Y Ω F R iTop
  obtain ⟨e, φ, hv, -, hc, -⟩ := holomorphicDeRhamDolbeaultAugmentation X d
  let i : holomorphicDeRhamSheaf X d a ≅ F := φ a
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let P := holomorphicDeRhamPresheaf X d a
  let ρ : P ⟶ F.obj := toSheafify J P ≫ i.hom.hom
  have hρ (U : Opens Y) (x : U)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op U)) a) :
      holomorphicFormValue d a Y U (ρ.app (op U) (Submodule.Quotient.mk θ)) x =
        chartEvaluation X d (op U) x.val a θ (extChartAt 𝓘(ℂ, Fin d → ℂ) x.val x.val) := by
    let y := extChartAt 𝓘(ℂ, Fin d → ℂ) x.val x.val
    have hy : y ∈ chartSectionDomain X d (op U) x.val := by
      refine ⟨(extChartAt _ x.val).map_source (mem_extChartAt_source x.val), ?_⟩
      show (extChartAt 𝓘(ℂ, Fin d → ℂ) x.val).symm y ∈ U
      rw [show (extChartAt 𝓘(ℂ, Fin d → ℂ) x.val).symm y = x.val from
        (extChartAt _ x.val).left_inv (mem_extChartAt_source x.val)]
      exact x.property
    have h := hc a U x θ y hy ((extChartAt 𝓘(ℝ, Fin d → ℂ) x).map_source
      (mem_extChartAt_source x))
    let t := (e a).hom.app (op U) (ρ.app (op U) (Submodule.Quotient.mk θ))
    change TauCeti.RoughForm.inChartAt t.val.val x (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) =
      (chartEvaluation X d (op U) x.val a θ y).restrictScalars ℝ at h
    rw [TauCeti.RoughForm.inChartAt_extChartAt_self] at h
    apply ContinuousAlternatingMap.ext
    intro v
    exact (hv a U _ x v).symm.trans (congrArg (fun z => z v) h)
  refine ⟨i, ?_⟩
  intro c
  let r := algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj
    (op (⊤ : Opens Y)))
  let m := scalarSheafEndomorphism (TopCat.of Y) R (op ⊤) iTop r Ω c
  let s := scalarHolomorphicDeRhamPresheaf X d a c
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J (P := P) _ _ F.property
  change toSheafify J P ≫ sheafifyMap J s ≫ i.hom.hom =
    toSheafify J P ≫ i.hom.hom ≫ m.hom
  refine (toSheafify_naturality_assoc J s i.hom.hom).symm.trans ?_
  refine Eq.trans (b := ρ ≫ m.hom) ?_ (Category.assoc (toSheafify J P) i.hom.hom m.hom)
  change s ≫ ρ = ρ ≫ m.hom
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro q
  obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective (p := chartEvaluationKernel X d U a) q
  let z : Ω.val.obj U := ρ.app U (Submodule.Quotient.mk θ)
  change ρ.app U (Submodule.Quotient.mk (c • θ)) = (m.hom.app U).hom z
  rw [show (m.hom.app U).hom z = (R.obj.map (iTop U)).hom (r c) • z from
    scalarSheafEndomorphism_hom_app_apply _ R _ iTop r Ω c U z]
  apply holomorphicFormValueInjective d a Y U.unop
  funext x
  rw [holomorphicFormValue_smul, hρ, chartEvaluation_smul]
  have hr : TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y U
      ((R.obj.map (iTop U)).hom (r c)) x = c := by
    simp [R, r, sheafCompose_obj_obj, TauCeti.holomorphicStructureSheaf.map_apply,
      TauCeti.holomorphicStructureSheaf.algebraMap_apply]
  rw [hr, show holomorphicFormValue d a Y U.unop z x = _ from hρ U.unop x θ]
  rfl

/-- Dolbeault's theorem for the sheaf of holomorphic `a`-forms placed in degree `a`: its
hypercohomology in degree `n = a + b` is additively isomorphic to the Dolbeault cohomology
`H^{a,b}(X(ℂ))`, and the isomorphism carries the map induced by multiplication by a complex
number `c` on the sheaf to scalar multiplication by `c`. -/
@[blueprint "single_holomorphic_forms_hypercohomology_dolbeault"]
theorem singleHolomorphicForms_hypercohomology_dolbeault
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (a b : ℕ) (n : ℤ) (hn : n = a + b) :
    ∃ e : Hypercohomology X
        ((HomologicalComplex.single (AnalyticAdditiveSheaf X) (ComplexShape.up ℤ) (a : ℤ)).obj
          ((holomorphicDeRhamComplexInt X).X (a : ℤ))) n ≃+
        TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ a b,
      ∀ (c : ℂ) (x : Hypercohomology X
          ((HomologicalComplex.single (AnalyticAdditiveSheaf X) (ComplexShape.up ℤ) (a : ℤ)).obj
            ((holomorphicDeRhamComplexInt X).X (a : ℤ))) n),
        e (hypercohomologyMap X
            ((HomologicalComplex.single (AnalyticAdditiveSheaf X) (ComplexShape.up ℤ) (a : ℤ)).map
              ((scalarHolomorphicDeRhamComplexInt X c).f (a : ℤ))) n x) = c • e x := by
  have hd := SmoothOfRelativeDimension.dim_eq (f := X.hom) d
  subst d
  let d := dim X.left
  let Y := ComplexPoint X
  let : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) Y
  let F := (holomorphicDeRhamComplexInt X).X (a : ℤ)
  let G := (SheafOfModules.toSheaf _).obj (holomorphicFormSheaf d a Y)
  let j : F ≅ holomorphicDeRhamSheaf X d a :=
    (holomorphicDeRhamComplex X d).extendXIso ComplexShape.embeddingUpNat (i := a) rfl
  obtain ⟨i, hi⟩ := holomorphicFormsScalarComparison X d a
  obtain ⟨u, hu⟩ := singleHypercohomologyComparison X F (a : ℤ) n b hn
  obtain ⟨v, hv⟩ := derivedSectionsComparison (TopCat.of Y) b F G (j ≪≫ i)
  let w : ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of Y))
      AddCommGrpCat.{0}).rightDerived b).obj G ≃+
      TauCeti.dolbeaultCohomology (Fin d → ℂ) Y ℂ a b :=
    dolbeaultCohomology_canonicalIsomorphism d a b Y
  refine ⟨(u.trans v).trans w, ?_⟩
  intro c x
  let f := (scalarHolomorphicDeRhamComplexInt X c).f (a : ℤ)
  have hj : f ≫ j.hom = j.hom ≫ (scalarHolomorphicDeRhamComplex X d c).f a :=
    HomologicalComplex.extendMap_f_comp_extendXIso_hom ComplexShape.embeddingUpNat
      (scalarHolomorphicDeRhamComplex X d c) (i := a) rfl
  have h := hv f _ ((Category.assoc f j.hom i.hom).symm.trans
    ((eq_whisker hj i.hom).trans ((Category.assoc _ _ _).trans
      ((whisker_eq j.hom (hi c)).trans (Category.assoc _ _ _).symm)))) (u x)
  change w (v (u (hypercohomologyMap X ((CochainComplex.singleFunctor _ (a : ℤ)).map f) n x))) =
    c • w (v (u x))
  rw [hu]
  refine (congrArg w h).trans ?_
  exact dolbeaultCohomology_canonicalIsomorphism_linear d a b Y c (v (u x))

end HodgeAtoms
