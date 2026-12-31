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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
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

/-- For arbitrary étale test objects, the canonical slice points give matching
composite section pairs when the underlying arrows agree. -/
@[blueprint "HodgeAtoms.Stack.chartSquare_compositePair"]
theorem chartSquare_compositePair (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient)
    (O₁ : AlgebraicSpaceEtaleObject (schemeStack W.U).toSchPseudofunctor)
    (O₂ : AlgebraicSpaceEtaleObject (schemeStack W'.U).toSchPseudofunctor) :
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let Z := Z₁
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  ∀ (pt : (sectionPairPresheaf W.toSource Z hX hU).obj (op O₁))
    (v : (sectionPairPresheaf (schemeStackMap sq.h) O₁ hU hU₂).obj (op O₂)),
  let f₁ := ((sliceChartFunctor hX Z).obj O₁).hom
  let f₂ := ((sliceChartFunctor hX' Z₂).obj O₂).hom
  let pt₂ : (sectionPairPresheaf W'.toSource Z₂ hX' hU₂).obj (op O₂) :=
    ⟨EtaleSiteHom.φ f₂, (EtaleSiteHom.iso f₂).symm⟩
  let cL := etaleCompositeSectionPair g W'.toSource hX hX' hU₂ Z Z₂ O₂ u pt₂
  let cR := etaleCompositeSectionPair W.toSource (schemeStackMap sq.h) hX hU hU₂ Z O₁ O₂ pt v
  pt.1 = EtaleSiteHom.φ f₁ →
  (∀ (Q : Scheme.{0}ᵒᵖ) (z : O₁.V.obj.obj Q),
    HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
      (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f₁ Q z).hom)) →
  cL.1 = cR.1 →
  cL = ⟨cR.1, cR.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O₂.v sq.c₁.symm⟩ := by
  intro Z₁ Z₂ u Z hU hU₂ pt v f₁ f₂ pt₂ cL cR hpt1_φ hpt1_α hc_fst
  have comp_heq_id_left : ∀ {C : Type 1} [Category.{0} C] {a b c : C} (hab : a = b)
      (m₁ : a ⟶ b) (m₂ : b ⟶ c), HEq m₁ (𝟙 a) → HEq (m₁ ≫ m₂) m₂ := by
    rintro C _ a _ c rfl m₁ m₂ hm
    cases eq_of_heq hm
    exact heq_of_eq (Category.id_comp m₂)
  have comp_heq_id_right : ∀ {C : Type 1} [Category.{0} C] {a b c : C} (hbc : b = c)
      (m₁ : a ⟶ b) (m₂ : b ⟶ c), HEq m₂ (𝟙 b) → HEq (m₁ ≫ m₂) m₁ := by
    rintro C _ a b _ rfl m₁ m₂ hm
    cases eq_of_heq hm
    exact heq_of_eq (Category.comp_id m₁)
  have map_heq_id : ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D] (F : C ⥤ D)
      {a b : C} (hab : a = b) (m : a ⟶ b), HEq m (𝟙 a) → HEq (F.map m) (𝟙 (F.obj a)) := by
    rintro C D _ _ F a _ rfl m hm
    cases eq_of_heq hm
    exact heq_of_eq (F.map_id a)
  have iso_hom_heq_id_of_inv : ∀ {C : Type 1} [Category.{0} C] {a b : C} (hab : a = b)
      (e : a ≅ b), HEq e.inv (𝟙 b) → HEq e.hom (𝟙 a) := by
    rintro C _ a _ rfl e hinv
    have hi : e.inv = 𝟙 a := eq_of_heq hinv
    have hh : e.hom = 𝟙 a := by
      have := e.hom_inv_id
      rw [hi, Category.comp_id] at this
      exact this
    exact heq_of_eq hh
  have whisker_eqToIso : ∀ {A B C : SchPseudofunctor.{0}} {f₁ f₂ : A ⟶ B} (heq : f₁ = f₂)
      (k : B ⟶ C) (Q : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : A.obj Q),
      HEq (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso heq) k).hom.as.app Q).toNatTrans.app y)
          (𝟙 ((k.app Q).toFunctor.obj ((f₁.app Q).toFunctor.obj y))) := by
    rintro A B C f₁ _ rfl k Q y
    refine heq_of_eq ?_
    change (k.app Q).toFunctor.map (𝟙 ((f₁.app Q).toFunctor.obj y)) = _
    exact (k.app Q).toFunctor.map_id _
  have discrete_hom_heq_id : ∀ (Q : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {a b : (schemeStack W.U).toSchPseudofunctor.obj Q} (m : a ⟶ b),
      a = b ∧ HEq m (𝟙 a) := by
    intro Q a b m
    rcases a with ⟨⟨a⟩⟩
    rcases b with ⟨⟨b⟩⟩
    obtain rfl : a = b := Discrete.eq_of_hom m
    exact ⟨rfl, heq_of_eq (Subsingleton.elim (α := (Discrete.mk a ⟶ Discrete.mk a)) m (𝟙 _))⟩
  have pair_ext : ∀ {φ₁ φ₂ : O₂.V ⟶ Z.V}
      (i₁ : @Iso ((ofAlgSpace O₂.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace O₂.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ₁.hom) Z.v)
        (Pseudofunctor.StrongTrans.vcomp O₂.v (W'.toSource.vcomp g)))
      (i₂ : @Iso ((ofAlgSpace O₂.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace O₂.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ₂.hom) Z.v)
        (Pseudofunctor.StrongTrans.vcomp O₂.v (W'.toSource.vcomp g)))
      (hφ : φ₁ = φ₂),
      (∀ (Q : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : O₂.V.obj.obj Q.as),
        HEq ((i₁.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z)))
            ((i₂.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z)))) →
      (⟨φ₁, i₁⟩ : (sectionPairPresheaf (W'.toSource.vcomp g) Z hX hU₂).obj (op O₂)) = ⟨φ₂, i₂⟩ := by
    intro φ₁ φ₂ i₁ i₂ hφ hα
    subst hφ
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro Q
    apply Cat.Hom₂.ext
    ext x
    rcases x with ⟨⟨z⟩⟩
    exact eq_of_heq (hα Q z)
  have hpair : cL = ⟨cR.1, cR.2 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O₂.v sq.c₁.symm⟩ := by
    refine pair_ext cL.2
      (cR.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O₂.v sq.c₁.symm)
      hc_fst fun Q z => ?_
    have hL : HEq ((cL.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z)))
        ((sq.c₁.inv.as.app Q).toNatTrans.app
          ((O₂.v.app Q).toFunctor.obj (ULift.up (Discrete.mk z)))) := by
      erw [etaleCompositeSectionPair_snd_app]
      have hpt2_id : (pt₂.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z)) =
          𝟙 ((W'.toSource.app Q).toFunctor.obj
            ((O₂.v.app Q).toFunctor.obj (ULift.up (Discrete.mk z)))) := rfl
      erw [hpt2_id, CategoryTheory.Functor.map_id, Category.comp_id]
      let x₂ : Z₂.V.obj.obj Q.as := pt₂.1.hom.app Q.as z
      have hab : (W.toSource.app Q).toFunctor.obj
            (((Pseudofunctor.ofPresheafMap (yoneda.map sq.h)).app Q).toFunctor.obj (ULift.up (Discrete.mk x₂))) =
          (W.toSource.app Q).toFunctor.obj
            (((schemeStackMap sq.h).app Q).toFunctor.obj (ULift.up (Discrete.mk x₂))) :=
        congrArg (fun F : (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor =>
          (W.toSource.app Q).toFunctor.obj ((F.app Q).toFunctor.obj (ULift.up (Discrete.mk x₂))))
          (schemeStackMap_def sq.h).symm
      exact comp_heq_id_left hab
        (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
          (eqToIso (schemeStackMap_def sq.h).symm) W.toSource).hom.as.app Q).toNatTrans.app
          (ULift.up (Discrete.mk x₂)))
        ((sq.c₁.inv.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x₂)))
        (whisker_eqToIso (schemeStackMap_def sq.h).symm W.toSource Q (ULift.up (Discrete.mk x₂)))
    have hR : HEq (((cR.2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O₂.v sq.c₁.symm).hom.as.app Q).toNatTrans.app
          (ULift.up (Discrete.mk z)))
        ((sq.c₁.inv.as.app Q).toNatTrans.app
          ((O₂.v.app Q).toFunctor.obj (ULift.up (Discrete.mk z)))) := by
      change HEq (((cR.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z))) ≫
          ((sq.c₁.inv.as.app Q).toNatTrans.app
            ((O₂.v.app Q).toFunctor.obj (ULift.up (Discrete.mk z)))))
        ((sq.c₁.inv.as.app Q).toNatTrans.app
          ((O₂.v.app Q).toFunctor.obj (ULift.up (Discrete.mk z))))
      let w₁ : O₁.V.obj.obj Q.as := v.1.hom.app Q.as z
      have hpt1_obj : (Z.v.app Q).toFunctor.obj (ULift.up (Discrete.mk (pt.1.hom.app Q.as w₁))) =
          (Z.v.app Q).toFunctor.obj ((O₁.v.app Q).toFunctor.obj (ULift.up (Discrete.mk w₁))) :=
        congrArg (fun k : O₁.V ⟶ Z.V =>
          (Z.v.app Q).toFunctor.obj (ULift.up (Discrete.mk (k.hom.app Q.as w₁)))) hpt1_φ
      have hpt1_id : HEq ((pt.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk w₁)))
          (𝟙 ((Z.v.app Q).toFunctor.obj (ULift.up (Discrete.mk (pt.1.hom.app Q.as w₁))))) := by
        let ew := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp pt.2 Q)).app
          (ULift.up (Discrete.mk w₁))
        have hinv : HEq ew.inv (𝟙 ((Z.v.app Q).toFunctor.obj
            ((O₁.v.app Q).toFunctor.obj (ULift.up (Discrete.mk w₁))))) := by
          have h := hpt1_α Q.as w₁
          rw [Pseudofunctor.StrongTrans.isoApp_hom] at h
          change HEq (((Pseudofunctor.StrongTrans.isoApp pt.2 Q).inv.toNatTrans).app
            (ULift.up (Discrete.mk w₁))) _
          rw [Pseudofunctor.StrongTrans.isoApp_inv]
          refine h.trans (heq_of_eq ?_)
          exact congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk w₁)))
            (Pseudofunctor.StrongTrans.isoApp_hom (EtaleSiteHom.iso
              ((sliceChartFunctor hX Z).obj O₁).hom) Q)
        have hhom := iso_hom_heq_id_of_inv hpt1_obj ew hinv
        erw [← Pseudofunctor.StrongTrans.isoApp_hom pt.2 Q]
        exact hhom
      obtain ⟨hv_obj, hv_id⟩ := discrete_hom_heq_id Q
        ((v.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z)))
      have hv_map_id := map_heq_id (W.toSource.app Q).toFunctor hv_obj
        ((v.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z))) hv_id
      have hcR_obj : (Z.v.app Q).toFunctor.obj (ULift.up (Discrete.mk (cR.1.hom.app Q.as z))) =
          (W.toSource.app Q).toFunctor.obj
            (((schemeStackMap sq.h).app Q).toFunctor.obj
              ((O₂.v.app Q).toFunctor.obj (ULift.up (Discrete.mk z)))) :=
        hpt1_obj.trans (congrArg (W.toSource.app Q).toFunctor.obj hv_obj)
      have hcR_id : HEq ((cR.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z)))
          (𝟙 ((Z.v.app Q).toFunctor.obj (ULift.up (Discrete.mk (cR.1.hom.app Q.as z))))) := by
        erw [etaleCompositeSectionPair_snd_app]
        exact (comp_heq_id_right (congrArg (W.toSource.app Q).toFunctor.obj hv_obj)
          ((pt.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk w₁)))
          ((W.toSource.app Q).toFunctor.map
            ((v.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z))))
          hv_map_id).trans hpt1_id
      exact comp_heq_id_left hcR_obj
        ((cR.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk z)))
        ((sq.c₁.inv.as.app Q).toNatTrans.app
          ((O₂.v.app Q).toFunctor.obj (ULift.up (Discrete.mk z))))
        hcR_id
    exact hL.trans hR.symm
  exact hpair

/-- Module pullback along compatible section pairs in a chart square
commutes with the comparison and any subsequent map of modules. -/
@[blueprint "HodgeAtoms.Stack.chartSquare_pullbackValues"]
theorem chartSquare_pullbackValues (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {U U₂ : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (hU₂ : IsDeligneMumford U₂)
    (a₀ : StackInGroupoids.Hom U X) (b₀ : StackInGroupoids.Hom U₂ X')
    (f₀ : StackInGroupoids.Hom U₂ U) (cell : @Iso (U₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (Pseudofunctor.StrongTrans.homCategory (F := U₂.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (b₀.vcomp g) (f₀.vcomp a₀))
    (Y : Mod(X.toSchPseudofunctor))
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Z₂ : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (u : (sectionPairPresheaf g Z hX hX').obj (op Z₂)) :
  let R := structureSheafCommRing X.toSchPseudofunctor
  let RU := structureSheafCommRing U.toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism a₀ hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod(U.toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let R₂ := structureSheafCommRing X'.toSchPseudofunctor
  let RU₂ := structureSheafCommRing U₂.toSchPseudofunctor
  let η₂ : Sheaf.RingedToposMorphism R₂ RU₂ := inducedEtaleRingedToposMorphism b₀ hX' hU₂
  let G := inducedEtaleRingedToposMorphism f₀ hU hU₂
  let H := Sheaf.modulePullback.{1} _ _ G
  let T := inducedEtaleRingedToposMorphism g hX hX'
  let cmp := (Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso g b₀ hX hX' hU₂) ≪≫
      Sheaf.modulePullbackCompIso.{1} T η₂).symm ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposTwoCellIso hX hU₂ cell) ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso a₀ f₀ hX hU hU₂) ≪≫
    Sheaf.modulePullbackCompIso.{1} η G
  ∀ (M : Mod(U.toSchPseudofunctor)) (γ : pull.obj Y ⟶ M)
    (O₁ : AlgebraicSpaceEtaleObject U.toSchPseudofunctor)
    (O₂ : AlgebraicSpaceEtaleObject U₂.toSchPseudofunctor)
    (pt : (sectionPairPresheaf a₀ Z hX hU).obj (op O₁))
    (pt₂ : (sectionPairPresheaf b₀ Z₂ hX' hU₂).obj (op O₂))
    (v : (sectionPairPresheaf f₀ O₁ hU hU₂).obj (op O₂)),
  let cL := etaleCompositeSectionPair g b₀ hX hX' hU₂ Z Z₂ O₂ u pt₂
  let cR := etaleCompositeSectionPair a₀ f₀ hX hU hU₂ Z O₁ O₂ pt v
  cL = ⟨cR.1, cR.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O₂.v cell.symm⟩ →
    ∀ y : Y.val.obj (op Z),
      (cmp.hom.app Y ≫ H.map γ).val.app (op O₂)
        (etaleSectionPullbackPub b₀ hX' hU₂ ((Sheaf.modulePullback _ _ T).obj Y)
          Z₂ O₂ pt₂ (etaleSectionPullbackPub g hX hX' Y Z Z₂ u y)) =
      etaleSectionPullbackPub f₀ hU hU₂ M O₁ O₂ v
        (γ.val.app (op O₁)
          (etaleSectionPullbackPub a₀ hX hU Y Z O₁ pt y)) := by
  intro R RU η pull R₂ RU₂ η₂ G H T cmp M γ O₁ O₂ pt pt₂ v cL cR hpair
  intro y
  let A := Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso g b₀ hX hX' hU₂) ≪≫
    Sheaf.modulePullbackCompIso.{1} T η₂
  let B₁ := Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposTwoCellIso hX hU₂ cell)
  let B₂₁ := Sheaf.modulePullbackTwoIso.{1}
    (etaleRingedToposCompositionIso a₀ f₀ hX hU hU₂)
  let B₂₂ := Sheaf.modulePullbackCompIso.{1} η G
  have hcompL : (A.hom.app Y).val.app (op O₂)
      (etaleSectionPullbackPub (b₀.vcomp g) hX hU₂ Y Z O₂ cL y) =
    etaleSectionPullbackPub b₀ hX' hU₂ ((Sheaf.modulePullback _ _ T).obj Y)
      Z₂ O₂ pt₂ (etaleSectionPullbackPub g hX hX' Y Z Z₂ u y) :=
    etaleSectionPullbackPub_comp_pub g b₀ hX hX' hU₂ Y Z Z₂ O₂ u pt₂ y
  have hstep2 : (B₁.hom.app Y).val.app (op O₂)
      (etaleSectionPullbackPub (b₀.vcomp g) hX hU₂ Y Z O₂ cL y) =
    etaleSectionPullbackPub (f₀.vcomp a₀) hX hU₂ Y Z O₂ cR y := by
    erw [hpair]
    exact etaleSectionPullbackPub_twoIso_pub hX hU₂ cell Y Z O₂ cR y
  have hstep3 : (B₂₂.hom.app Y).val.app (op O₂)
      ((B₂₁.hom.app Y).val.app (op O₂)
        (etaleSectionPullbackPub (f₀.vcomp a₀) hX hU₂ Y Z O₂ cR y)) =
    etaleSectionPullbackPub f₀ hU hU₂ (pull.obj Y) O₁ O₂ v
      (etaleSectionPullbackPub a₀ hX hU Y Z O₁ pt y) :=
    etaleSectionPullbackPub_comp_pub a₀ f₀ hX hU hU₂ Y Z O₁ O₂ pt v y
  have hstep4 : (H.map γ).val.app (op O₂)
      (etaleSectionPullbackPub f₀ hU hU₂ (pull.obj Y) O₁ O₂ v
        (etaleSectionPullbackPub a₀ hX hU Y Z O₁ pt y)) =
    etaleSectionPullbackPub f₀ hU hU₂ M O₁ O₂ v
      (γ.val.app (op O₁) (etaleSectionPullbackPub a₀ hX hU Y Z O₁ pt y)) :=
    (etaleSectionPullbackPub_naturality_pub f₀ hU hU₂ γ O₁ O₂ v
      (etaleSectionPullbackPub a₀ hX hU Y Z O₁ pt y)).symm
  have chain : ∀ {L₁ L₂ L₃ L₄ L₅ L₆ : Mod(U₂.toSchPseudofunctor)}
      (a : L₁ ≅ L₂) (b : L₁ ⟶ L₃) (c : L₃ ⟶ L₄) (d : L₄ ⟶ L₅) (k : L₅ ⟶ L₆)
      {x : L₁.val.obj (op O₂)} {t : L₂.val.obj (op O₂)} {z : L₃.val.obj (op O₂)}
      {w : L₅.val.obj (op O₂)} {r : L₆.val.obj (op O₂)},
      a.hom.val.app (op O₂) x = t → b.val.app (op O₂) x = z →
      d.val.app (op O₂) (c.val.app (op O₂) z) = w → k.val.app (op O₂) w = r →
      ((a.inv ≫ b ≫ c ≫ d) ≫ k).val.app (op O₂) t = r := by
    rintro L₁ L₂ L₃ L₄ L₅ L₆ a b c d k x _ _ _ _ rfl rfl rfl rfl
    have hi : a.inv.val.app (op O₂) (a.hom.val.app (op O₂) x) = x := by
      change (a.hom ≫ a.inv).val.app (op O₂) x = x
      rw [a.hom_inv_id]
      rfl
    exact congrArg (fun u => ((b ≫ c ≫ d) ≫ k).val.app (op O₂) u) hi
  exact chain (A.app Y) (B₁.hom.app Y) (B₂₁.hom.app Y) (B₂₂.hom.app Y) (H.map γ)
    hcompL hstep2 hstep3 hstep4

/-- The two routes for evaluating a section agree after applying the square comparison. -/
theorem chartSquare_section (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient)
    (Y : Mod(X.toSchPseudofunctor)) :
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W).object
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let trivialChart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U trivialChart.v trivialChart.isEtale
  let opens : W.U.Opens ≌ AsSmall.{1} W.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  let R₂ := structureSheafCommRing X'.toSchPseudofunctor
  let Z₂ := (normalSheafChartEtaleObject W').object
  let hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  let hP₂ : IsDeligneMumford (schemeStack W'.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)
  let RU₂ := structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor
  let η₂ : Sheaf.RingedToposMorphism R₂ RU₂ := inducedEtaleRingedToposMorphism W'.toSource hX' hU₂
  let pull₂ : Mod(X'.toSchPseudofunctor) ⥤ Mod((schemeStack W'.U).toSchPseudofunctor) := Sheaf.modulePullback R₂ RU₂ η₂
  let D₂ := dmStackDerivedPullback W'.toSource hX' hU₂
  letI : pull₂.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₂ RU₂ η₂).choose
  let trivialChart₂ := ((schemeEtaleComparisonFunctor W'.U).obj (Scheme.Etale.mk (𝟙 W'.U))).object
  let opensSite₂ := zariskiRestrictionSiteFunctor (schemeStack W'.U).toSchPseudofunctor W'.U trivialChart₂.v trivialChart₂.isEtale
  let opens₂ : W'.U.Opens ≌ AsSmall.{1} W'.U.Opens := AsSmall.equiv
  let eps₂ := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W'.U
  let uD₂ := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps₂)
  let G := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hU₂
  let H := Sheaf.modulePullback.{1} _ _ G
  let T := inducedEtaleRingedToposMorphism g hX hX'
  let cmp := (Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso g W'.toSource hX hX' hU₂) ≪≫
      Sheaf.modulePullbackCompIso.{1} T η₂).symm ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposTwoCellIso hX hU₂ sq.c₁) ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso W.toSource (schemeStackMap sq.h) hX hU hU₂) ≪≫
    Sheaf.modulePullbackCompIso.{1} η G
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor)) (γ : pull.obj Y ⟶ M)
    (pt : (sectionPairPresheaf W.toSource Z hX hU).obj (op (opensSite.obj ⊤))),
    (∃ f : ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    ∃ (pt₂ : (sectionPairPresheaf W'.toSource Z₂ hX' hU₂).obj (op (opensSite₂.obj ⊤)))
      (v : (sectionPairPresheaf (schemeStackMap sq.h) (opensSite.obj ⊤) hU hU₂).obj (op (opensSite₂.obj ⊤))),
    (∃ f : ((sliceChartFunctor hX' Z₂).obj (opensSite₂.obj ⊤)).left ⟶ Z₂,
      f = ((sliceChartFunctor hX' Z₂).obj (opensSite₂.obj ⊤)).hom ∧ pt₂.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite₂.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt₂.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    ∀ y : Y.val.obj (op Z),
      (cmp.hom.app Y ≫ H.map γ).val.app (op (opensSite₂.obj ⊤))
        (etaleSectionPullbackPub W'.toSource hX' hU₂ ((Sheaf.modulePullback _ _ T).obj Y)
          Z₂ (opensSite₂.obj ⊤) pt₂ (etaleSectionPullbackPub g hX hX' Y Z Z₂ u y)) =
      etaleSectionPullbackPub (schemeStackMap sq.h) hU hU₂ M (opensSite.obj ⊤) (opensSite₂.obj ⊤) v
        (γ.val.app (op (opensSite.obj ⊤))
          (etaleSectionPullbackPub W.toSource hX hU Y Z (opensSite.obj ⊤) pt y)) := by
  intro Z₁ Z₂₀ u R Z hU hP RU η pull D trivialChart opensSite opens eps uD
    R₂ Z₂ hU₂ hP₂ RU₂ η₂ pull₂ D₂ trivialChart₂ opensSite₂ opens₂ eps₂ uD₂
    G H T cmp M γ pt hp
  let O₁ := opensSite.obj ⊤
  let O₂ := opensSite₂.obj ⊤
  let f₂ := ((sliceChartFunctor hX' Z₂).obj O₂).hom
  let pt₂ : (sectionPairPresheaf W'.toSource Z₂ hX' hU₂).obj (op O₂) :=
    ⟨EtaleSiteHom.φ f₂, (EtaleSiteHom.iso f₂).symm⟩
  let hTop : ((W'.U.restrictFunctor ⋙ Over.forget W'.U).obj ⊤) ⟶
      ((W.U.restrictFunctor ⋙ Over.forget W.U).obj ⊤) :=
    (⊤ : W'.U.Opens).ι ≫ sq.h ≫ W.U.topIso.inv
  have hhTop : hTop ≫ (⊤ : W.U.Opens).ι = (⊤ : W'.U.Opens).ι ≫ sq.h := by
    change ((⊤ : W'.U.Opens).ι ≫ sq.h ≫ W.U.topIso.inv) ≫ W.U.topIso.hom = _
    rw [Category.assoc, Category.assoc, W.U.topIso.inv_hom_id, Category.comp_id]
  let v₁ : O₂.V ⟶ O₁.V := AlgSpace.ofScheme.map hTop
  have hO₁_v : ∀ (Q : Scheme.{0}ᵒᵖ) (w : O₁.V.obj.obj Q),
      (O₁.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
        ULift.up (Discrete.mk
          ((show Q.unop ⟶ (W.U.restrictFunctor ⋙ Over.forget W.U).obj ⊤ from w) ≫
            (⊤ : W.U.Opens).ι)) := by
    intro Q w
    refine (schemeEtaleComparisonFunctor_obj_v_app_obj W.U (Scheme.Etale.mk (𝟙 W.U)) Q
      ((show Q.unop ⟶ (W.U.restrictFunctor ⋙ Over.forget W.U).obj ⊤ from w) ≫
        (⊤ : W.U.Opens).ι)).trans ?_
    exact congrArg (fun a : Q.unop ⟶ W.U => ULift.up.{1} (Discrete.mk a))
      (Category.comp_id ((show Q.unop ⟶ (W.U.restrictFunctor ⋙ Over.forget W.U).obj ⊤ from w) ≫
        (⊤ : W.U.Opens).ι))
  have hO₂_v : ∀ (Q : Scheme.{0}ᵒᵖ) (w : O₂.V.obj.obj Q),
      (O₂.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
        ULift.up (Discrete.mk
          ((show Q.unop ⟶ (W'.U.restrictFunctor ⋙ Over.forget W'.U).obj ⊤ from w) ≫
            (⊤ : W'.U.Opens).ι)) := by
    intro Q w
    refine (schemeEtaleComparisonFunctor_obj_v_app_obj W'.U (Scheme.Etale.mk (𝟙 W'.U)) Q
      ((show Q.unop ⟶ (W'.U.restrictFunctor ⋙ Over.forget W'.U).obj ⊤ from w) ≫
        (⊤ : W'.U.Opens).ι)).trans ?_
    exact congrArg (fun a : Q.unop ⟶ W'.U => ULift.up.{1} (Discrete.mk a))
      (Category.comp_id ((show Q.unop ⟶ (W'.U.restrictFunctor ⋙ Over.forget W'.U).obj ⊤ from w) ≫
        (⊤ : W'.U.Opens).ι))
  have hstrong_ext : ∀ {F : SchPseudofunctor.{0}}
      (α β : F.StrongTrans (schemeStack W.U).toSchPseudofunctor),
      (∀ b, α.app b = β.app b) → α = β := by
    rintro F ⟨a₁, n₁, _, _, _⟩ ⟨a₂, n₂, _, _, _⟩ h
    obtain rfl : a₁ = a₂ := funext h
    obtain rfl : @n₁ = @n₂ := by
      funext b c k
      apply Iso.ext
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    rfl
  have hv_eq : Pseudofunctor.StrongTrans.vcomp (ofPresheafHom v₁.hom) O₁.v =
      Pseudofunctor.StrongTrans.vcomp O₂.v (schemeStackMap sq.h) := by
    refine hstrong_ext _ _ fun b => ?_
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro x
      rcases b with ⟨Q⟩
      rcases x with ⟨⟨z⟩⟩
      change (O₁.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk (v₁.hom.app Q z))) =
        ((schemeStackMap sq.h).app ⟨Q⟩).toFunctor.obj
          ((O₂.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk z)))
      rw [hO₁_v Q (v₁.hom.app Q z), hO₂_v Q z, schemeStackMap_def sq.h]
      change ULift.up (Discrete.mk
          (((show Q.unop ⟶ (W'.U.restrictFunctor ⋙ Over.forget W'.U).obj ⊤ from z) ≫ hTop) ≫
            (⊤ : W.U.Opens).ι)) =
        ULift.up (Discrete.mk
          (((show Q.unop ⟶ (W'.U.restrictFunctor ⋙ Over.forget W'.U).obj ⊤ from z) ≫
            (⊤ : W'.U.Opens).ι) ≫ sq.h))
      let m : Q.unop ⟶ (W'.U.restrictFunctor ⋙ Over.forget W'.U).obj ⊤ := z
      exact congrArg (fun a : Q.unop ⟶ W.U => ULift.up.{1} (Discrete.mk a))
        ((Category.assoc m hTop _).trans ((congrArg (m ≫ ·) hhTop).trans
          (Category.assoc m (⊤ : W'.U.Opens).ι sq.h).symm))
    · intros; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
  let v : (sectionPairPresheaf (schemeStackMap sq.h) O₁ hU hU₂).obj (op O₂) :=
    ⟨v₁, @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace O₂.V).toSchPseudofunctor)
        (G := (schemeStack W.U).toSchPseudofunctor)) _ _ hv_eq⟩
  refine ⟨pt₂, v, ⟨f₂, rfl, rfl, fun _ _ => HEq.rfl⟩, ?_⟩
  obtain ⟨f₁, rfl, hpt1_φ, hpt1_α⟩ := hp
  have hslice₁ : sliceMap (V := AlgSpace.ofScheme.obj W.U) O₁ = AlgSpace.ofScheme.map (⊤ : W.U.Opens).ι := by
    apply ObjectProperty.hom_ext
    ext Q w
    change HodgeAtoms.Stack.pt (AlgSpace.ofScheme.obj W.U).obj
        ((O₁.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk w))) =
      (show Q.unop ⟶ (W.U.restrictFunctor ⋙ Over.forget W.U).obj ⊤ from w) ≫ (⊤ : W.U.Opens).ι
    rw [hO₁_v Q w]
    rfl
  have hslice₂ : sliceMap (V := AlgSpace.ofScheme.obj W'.U) O₂ = AlgSpace.ofScheme.map (⊤ : W'.U.Opens).ι := by
    apply ObjectProperty.hom_ext
    ext Q w
    change HodgeAtoms.Stack.pt (AlgSpace.ofScheme.obj W'.U).obj
        ((O₂.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk w))) =
      (show Q.unop ⟶ (W'.U.restrictFunctor ⋙ Over.forget W'.U).obj ⊤ from w) ≫ (⊤ : W'.U.Opens).ι
    rw [hO₂_v Q w]
    rfl
  let cL := etaleCompositeSectionPair g W'.toSource hX hX' hU₂ Z Z₂ O₂ u pt₂
  let cR := etaleCompositeSectionPair W.toSource (schemeStackMap sq.h) hX hU hU₂ Z O₁ O₂ pt v
  have hc_fst : cL.1 = cR.1 := by
    rw [etaleCompositeSectionPair_fst, etaleCompositeSectionPair_fst]
    have hpt1_eq : pt.1 = AlgSpace.ofScheme.map (⊤ : W.U.Opens).ι := hpt1_φ.trans hslice₁
    have hpt2_eq : pt₂.1 = AlgSpace.ofScheme.map (⊤ : W'.U.Opens).ι := hslice₂
    rw [hpt2_eq, hpt1_eq]
    change AlgSpace.ofScheme.map (⊤ : W'.U.Opens).ι ≫ AlgSpace.ofScheme.map sq.h =
      AlgSpace.ofScheme.map hTop ≫ AlgSpace.ofScheme.map (⊤ : W.U.Opens).ι
    exact (AlgSpace.ofScheme.map_comp _ _).symm.trans
      ((congrArg AlgSpace.ofScheme.map hhTop.symm).trans (AlgSpace.ofScheme.map_comp _ _))
  have hpair : cL = ⟨cR.1, cR.2 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O₂.v sq.c₁.symm⟩ :=
    chartSquare_compositePair hX hX' sq O₁ O₂ pt v hpt1_φ hpt1_α hc_fst
  exact chartSquare_pullbackValues hX hX' hU hU₂ W.toSource W'.toSource (schemeStackMap sq.h)
    sq.c₁ Y Z Z₂ u M γ O₁ O₂ pt pt₂ v hpair

end HodgeAtoms.Stack


