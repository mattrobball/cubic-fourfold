module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_values
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_duals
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

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- The two halves of a conormal frame have only their family of sections in common. -/
theorem IsConormalFrame.parts (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) {n : ℕ} (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point)) :
    IsConormalFrame hX hS A d ψ N dualIso c w s →
  ∃ e : Fin n → Y.val.obj (op (normalSheafChartEtaleObject c).object),
  (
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
  ∃ (M : Mod((schemeStack c.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf c.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap c.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj Y ⟶ M)
    (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (opensSite.obj ⊤))),
    isChartConormalEnd c.i I M modelM closed ∧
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
        (letI := c.isClosedImmersion; Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ (w k)))))) ∧
  (
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  ∃ (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
    (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z)),
    ∑ k, π k ≫ ι k = 𝟙 _ ∧
    (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = e k) ∧
    (∀ i k, evaluateSheafDualSection R Y Z (e k)
        (dualIso.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (t i))) =
      (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
        (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
    ∀ k, (t k).1 (Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)) = s k) := by
  rw [isConormalFrame_iff]
  rintro ⟨M, r, I, a, γ, y, pt, ι, π, t, he, hr, hp, hv, hd⟩
  exact ⟨y, ⟨M, r, I, a, γ, pt, he, hr, hp, hv⟩, ι, π, t, hd⟩

/-- Conormal values and a dual splitting for the same sections form a frame. -/
theorem isConormalFrame_of_parts (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) {n : ℕ} (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point)) :
  (
  ∃ e : Fin n → Y.val.obj (op (normalSheafChartEtaleObject c).object),
  (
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
  ∃ (M : Mod((schemeStack c.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf c.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap c.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj Y ⟶ M)
    (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (opensSite.obj ⊤))),
    isChartConormalEnd c.i I M modelM closed ∧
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
        (letI := c.isClosedImmersion; Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ (w k)))))) ∧
  (
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  ∃ (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
    (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z)),
    ∑ k, π k ≫ ι k = 𝟙 _ ∧
    (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = e k) ∧
    (∀ i k, evaluateSheafDualSection R Y Z (e k)
        (dualIso.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (t i))) =
      (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
        (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
    ∀ k, (t k).1 (Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)) = s k)) → IsConormalFrame hX hS A d ψ N dualIso c w s := by
  rw [isConormalFrame_iff]
  rintro ⟨y, ⟨M, r, I, a, γ, pt, he, hr, hp, hv⟩, ι, π, t, hd⟩
  exact ⟨M, r, I, a, γ, y, pt, ι, π, t, he, hr, hp, hv, hd⟩

/-- Given a square of relative embedding charts for maps from Deligne–Mumford stacks to algebraic stacks, take a globally two-term presented derived arrow to the lower relative cotangent complex and a module identifying with the dual negative term. A conormal frame pulls back along the chart square to a conormal frame for the derived pullback arrow followed by cotangent descent, with the induced dual identification. Its sections are the conormal images and the restrictions along the chart point map. -/
theorem IsConormalFrame.map_square (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual)
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) {n : ℕ}
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤)) (s : Fin n → N.carrier.val.obj (op W.point))
    (h : IsConormalFrame hX hS A P.differential (P.iso.hom ≫ m) N dualIso W w s) :
    IsConormalFrame hX' hS' A' ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).map P.differential)
      ((pullbackPresentationIso g hX hX' P).hom ≫ (dmStackDerivedPullback g hX hX').map m ≫
        (RelativeDmCotangentDescent hX hX' hS hS' p p' g i e A A').val)
      (stackFiniteLocallyFree_pullback g N) (dualTermIso hX hX' g N P.neg P.neg_locallyFree dualIso) W'
      (fun k => sq.conormalSection (w k)) (fun k => N.carrier.val.map sq.pointMap.op (s k)) := by
  obtain ⟨y, hv, hd⟩ :=
    (IsConormalFrame.parts hX hS A P.differential (P.iso.hom ≫ m) N dualIso W w s) h
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let y' := fun k => etaleSectionPullbackPub g hX hX' P.neg Z₁ Z₂ u (y k)
  refine (isConormalFrame_of_parts _ _ _ _ _ _ _ _ _ _) ⟨y', ?_, ?_⟩
  · exact conormalValues_map_square hX hX' hS hS' A A' P m sq w y hv
  · exact dualFrame_map_square hX hX' P N dualIso sq s y hd

end HodgeAtoms.Stack
