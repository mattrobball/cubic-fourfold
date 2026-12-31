module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.def.stack_layer.stack_points_map
public import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.normalized_input
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_conormal
import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open TauCeti.SheafOfModules (ringCatSheaf)


set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
set_option cleanup.letToHave false

open Opposite TopologicalSpace Order

open scoped Classical

open scoped AlgebraicGeometry


open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits
-- Module on big-site sections and Category (Over Z₀) need unfolding the chart point.
set_option backward.isDefEq.respectTransparency false in
/-- A paired cotangent representative whose ambient differential gives the
prescribed degree-zero images of a family of equations. -/
structure ConeSpecializationDifferentialFrame
    {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom M B)
    {r₁ r₀ : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (A : RelativeConeEmbeddingChart p.left) (s : A.P ⟶ Spec (.of k)) (n : ℕ)
    (α : Fin n → Γ(A.P, ⊤))
    (b₀ : Module.Basis (Fin n) Γ(A.U, ⊤) (hE.M₁.carrier.val.obj (op A.point)))
    (v : Fin n → Γ(A.i.ker.sheaf, ⊤)) : Prop where
  out :
      let Pres : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
        RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
          (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
          E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
      letI := A.isClosedImmersion
        let w₁ := fun i => Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.inv ⊤
          (A.i.pullbackSections A.i.ker.sheaf ⊤ (v i))
        ∀ [Algebra k Γ(A.P, ⊤)] (_ : ∀ x, algebraMap k Γ(A.P, ⊤) x = s.appTop ((Scheme.ΓSpecIso (.of k)).inv x)),
        let Z₀ := (normalSheafChartEtaleObject A).object
        ∃ (y : Fin n → Pres.neg.val.obj (op Z₀)) (M₀ : A.U.Modules)
          (ω : KaehlerDifferential k Γ(A.P, ⊤) →ₛₗ[A.i.appTop.hom] Γ(M₀, ⊤))
          (v₀ : Γ(M₀, ⊤) ≃+ Pres.zero.val.obj (op Z₀))
          (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE.M₁.carrier Z₀)),
          (∀ i, (ub i).1 (Functor.elementsMk Z₀.V.obj (op A.U) (𝟙 A.U)) = b₀ i) ∧
          (∀ i h, evaluateSheafDualSection (structureSheafCommRing M.X.toSchPseudofunctor) Pres.neg Z₀
            (y h) (hE.dualIso₁.hom.val.app (op Z₀) (stackFiniteLocallyFree_toEtaleSection hE.M₁ (op Z₀) (ub i))) =
              if i = h then 1 else 0) ∧
          (∀ (r : Γ(A.U, ⊤)) x, v₀ (r • x) =
            chartRingSection M.X Z₀ ((representedGlobalSectionsEvaluation A.U).symm r) • v₀ x) ∧
          (∀ i, v₀ (ω (KaehlerDifferential.D k Γ(A.P, ⊤) (α i))) =
            Pres.differential.val.app (op Z₀) (y i)) ∧
      (
      let R := structureSheafCommRing M.X.toSchPseudofunctor
      let Z₀ := (normalSheafChartEtaleObject A).object
      let hU : IsDeligneMumford (schemeStack A.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.U)
      let hP : IsDeligneMumford (schemeStack A.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.P)
      let RU := structureSheafCommRing (schemeStack A.U).toSchPseudofunctor
      let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism A.toSource hM.1 hU
      let pull : DifferentialStackModules M.X ⥤ SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack A.U).toSchPseudofunctor)) := Sheaf.modulePullback R RU η
      let D := dmStackDerivedPullback A.toSource hM.1 hU
      letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
      let trivialChart := ((schemeEtaleComparisonFunctor A.U).obj (Scheme.Etale.mk (𝟙 A.U))).object
      let opensSite := zariskiRestrictionSiteFunctor (schemeStack A.U).toSchPseudofunctor A.U trivialChart.v trivialChart.isEtale
      let opens : A.U.Opens ≌ AsSmall.{1} A.U.Opens := AsSmall.equiv
      let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism A.U
      let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
      ∃ (F₁ : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack A.U).toSchPseudofunctor)))
        (modelM : uliftModulePresheaf.{1} A.U.ringCatSheaf.obj ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf A.U F₁)
        (IP : RelativeDmCotangentPresentation (schemeStackMap A.i))
        (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (IP.cotangentObject hU hP.isAlgebraicStack) ≅
          ((DerivedCategory.singleFunctor _ 0).obj F₁)⟦(1 : ℤ)⟧)
        (γ : pull.obj Pres.neg ⟶ F₁)
        (pt : (sectionPairPresheaf A.toSource Z₀ hM.1 hU).obj (op (opensSite.obj ⊤))),
        isChartConormalEnd A.i IP F₁ modelM closed ∧
        RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
          (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) Pres.differential (by decide)) F₁
          (D.map (Pres.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hM.1 hU hB.1 hP.isAlgebraicStack p.left (schemeStackMap A.i)
            A.toSource A.toTarget A.overTarget.symm E.presentation IP).val ≫ conormalTruncationMap closed)
          (pull.map (doubleXIso₀ Pres.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
        (∃ f : ((sliceChartFunctor hM.1 Z₀).obj (opensSite.obj ⊤)).left ⟶ Z₀,
          f = ((sliceChartFunctor hM.1 Z₀).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
          ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
            HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
              (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
        (∀ k, γ.val.app (op (opensSite.obj ⊤))
            (etaleSectionPullbackPub A.toSource hM.1 hU Pres.neg Z₀ (opensSite.obj ⊤) pt (y k)) =
          (uD.hom.app F₁).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
            (letI := A.isClosedImmersion; Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.hom ⊤ (w₁ k))))))
end HodgeAtoms
