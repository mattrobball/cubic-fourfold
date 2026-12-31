module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.frame_representative
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.end_comparison
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

/-- The canonical direct image comparison intertwines evaluation of a module map at the whole chart. -/
theorem coneSpecialization_directImageValue {U : Scheme.{0}}
    {M N : Mod((schemeStack U).toSchPseudofunctor)} (b : M ⟶ N) :
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U trivialChart.v trivialChart.isEtale
    let V := op ((show U.Opens ≌ AsSmall.{1} U.Opens from AsSmall.equiv).functor.obj ⊤)
    let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    ∀ x : ((Sheaf.moduleDirectImage eps).obj M).val.obj V,
      b.val.app (op (opensSite.obj ⊤)) ((uD.hom.app M).hom.app V x) =
        (uD.hom.app N).hom.app V (((Sheaf.moduleDirectImage eps).map b).val.app V x) := by
  intros
  rfl

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
/-- A conormal frame gives a representative in any fixed conormal model of the chart,
with its values on the sections of the frame preserved. -/
theorem coneSpecialization_fixedRepresentative (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) {n : ℕ} (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point)) :
    IsConormalFrame hX hS A d ψ N dualIso c w s →
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  let hU : IsDeligneMumford (schemeStack c.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let hP : IsDeligneMumford (schemeStack c.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism c.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack c.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback c.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let trivialChart := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack c.U).toSchPseudofunctor c.U trivialChart.v trivialChart.isEtale
  let opens : c.U.Opens ≌ AsSmall.{1} c.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism c.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∀ (M : Mod((schemeStack c.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf c.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap c.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
,
    isChartConormalEnd c.i I M modelM closed →
    ∃ (e : Fin n → Y.val.obj (op (normalSheafChartEtaleObject c).object))
    (γ : pull.obj Y ⟶ M)
    (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (opensSite.obj ⊤))),
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) M
      (D.map ψ ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap c.i)
        c.toSource c.toTarget c.overTarget.symm A I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    (∃ f : ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    (∀ k, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub c.toSource hX hU Y Z (opensSite.obj ⊤) pt (e k)) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := c.isClosedImmersion; Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ (w k))))) := by
  intro hw R Z hU hP RU η pull D trivialChart opensSite opens eps uD M modelM I closed hc
  let _ : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  obtain ⟨e, ⟨M', r', I', closed', γ, pt, h', hγ, hpt, hv⟩, _⟩ :=
    IsConormalFrame.parts hX hS A d ψ N dualIso c w s hw
  obtain ⟨b, hb, he⟩ := isChartConormalEnd.compare c.i I' I M' M r' modelM closed' closed h' hc
  have ht := dmCotangentComparisonChangeTarget (f' := schemeStackMap c.i) hX hU hS hP.isAlgebraicStack
    c.toSource c.toTarget c.overTarget.symm A I' I
  refine ⟨e, γ ≫ b.hom, pt, ?_, hpt, ?_⟩
  · have hr := hγ.comp_map b.hom
    rw [Category.assoc, Category.assoc, ← hb, ← Category.assoc _ _ (conormalTruncationMap closed),
      ht, Category.assoc] at hr
    exact hr
  · intro k
    change b.hom.val.app _ (γ.val.app _ _) = _
    rw [hv]
    let := c.isClosedImmersion
    rw [← he ⊤ (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ (w k))]
    dsimp only [uD, eps, opens, opensSite, trivialChart]
    have hval := coneSpecialization_directImageValue (U := c.U) (M := M') (N := M) b.hom
        (r'.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ (w k))))
    with_reducible exact hval

end HodgeAtoms.Stack
