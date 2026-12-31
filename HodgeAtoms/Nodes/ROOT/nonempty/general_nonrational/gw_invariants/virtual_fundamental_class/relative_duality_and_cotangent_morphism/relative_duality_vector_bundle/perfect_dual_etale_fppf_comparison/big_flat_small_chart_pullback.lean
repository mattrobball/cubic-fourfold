module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_chart_map_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- Fibre products of scheme charts over a common chart exist (as scheme pullbacks),
and cones in schemes over `S` factor through them. Step of
`big_flat_small_chart_scheme_pullback_pushforward`. -/
@[blueprint "big_flat_small_chart_pullback"]
theorem bigFlatSmallChartPullback
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {A B X : SchemeCharts(sliceExtension F)} (f : A ⟶ X) (g : B ⟶ X) :
    ∃ (C : SchemeCharts(sliceExtension F)) (p : C ⟶ A) (r : C ⟶ B),
      p ≫ f = r ≫ g ∧
      ∀ {W : Over S}
        (u : W ⟶ (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj A)
        (v : W ⟶ (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj B),
        u ≫ (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map f =
          v ≫ (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map g →
        ∃ w : W ⟶ (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj C,
          w ≫ (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map p = u := by
  have hobj : ∀ D : SchemeCharts(sliceExtension F),
      ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj D).left = D.U :=
    fun D => ((schemeChartToBigFlatPrefunctor (sliceExtension F)).obj D).fiber.2
  have hmap : ∀ {D E : SchemeCharts(sliceExtension F)} (h : D ⟶ E),
      ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map h).left =
        eqToHom (hobj D) ≫
          AlgSpace.ofScheme.preimage (D.chart.inv ≫ h.hom.φ ≫ E.chart.hom) ≫
            eqToHom (hobj E).symm := by
    intro D E h
    have hnat : (totalProj F).map (sliceExtensionTotalComparison F |>.map
        ((schemeChartToBigFlatPrefunctor (sliceExtension F)).map h)) ≫
        eqToHom (((schemeChartToBigFlatPrefunctor (sliceExtension F)).obj E).fiber.2) =
      eqToHom (((schemeChartToBigFlatPrefunctor (sliceExtension F)).obj D).fiber.2) ≫
        ((schemeChartToBigFlatPrefunctor (sliceExtension F)).map h).base :=
      (sliceExtensionTotalComparisonProjection F).hom.naturality
        ((schemeChartToBigFlatPrefunctor (sliceExtension F)).map h)
    have h2 := congrArg (· ≫ eqToHom
      (((schemeChartToBigFlatPrefunctor (sliceExtension F)).obj E).fiber.2).symm) hnat
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
    exact h2
  let fU : A.U ⟶ X.U :=
    AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom)
  let gU : B.U ⟶ X.U :=
    AlgSpace.ofScheme.preimage (B.chart.inv ≫ g.hom.φ ≫ X.chart.hom)
  have hfUmap : AlgSpace.ofScheme.map fU = A.chart.inv ≫ f.hom.φ ≫ X.chart.hom :=
    AlgSpace.ofScheme.map_preimage _
  have hgUmap : AlgSpace.ofScheme.map gU = B.chart.inv ≫ g.hom.φ ≫ X.chart.hom :=
    AlgSpace.ofScheme.map_preimage _
  have hfU' : Etale fU := bigFlatSmallChartMapEtale F f
  have hgU' : Etale gU := bigFlatSmallChartMapEtale F g
  have hfst' : Etale (pullback.fst fU gU) := by
    haveI := hgU'
    infer_instance
  have hiso : ∀ {V W : AlgSpace.{0}} (i : V ≅ W), IsEtaleSpaceHom i.hom := by
    intro V W i
    rw [isEtaleSpaceHom_iff]
    refine ⟨fun T => (ofAlgSpace V).isGroupoid T, fun T => (ofAlgSpace W).isGroupoid T,
      fun T t => ?_⟩
    obtain ⟨R, eR, hb⟩ := exists_spaceRep_toBase_eq (X := V) (Y := W)
      (m := CategoryTheory.Pseudofunctor.ofPresheafMap i.hom.hom) (t := t)
      (isAlgebraicSpace_pullback i.hom.hom (homOfStrongTrans t)
        V.property (IsAlgebraicSpace.yoneda_obj T) W.property)
      (IsPullback.of_hasPullback i.hom.hom (homOfStrongTrans t))
    refine ⟨R, ?_⟩
    have key : ∀ {S : SchemePresheaf.{0}}
        (hS : IsAlgebraicSpace S) (eS : S = pullback i.hom.hom (homOfStrongTrans t)),
        HoldsViaSome @Etale (eqToHom eS ≫ pullback.snd i.hom.hom (homOfStrongTrans t)) := by
      rintro S hS rfl
      rw [eqToHom_refl, Category.id_comp]
      have hq : IsIso (pullback.snd i.hom.hom (homOfStrongTrans t)) := inferInstance
      obtain ⟨U0, a0, ha0⟩ := hS.exists_etaleAtlas
      refine ⟨⟨U0, a0, ha0⟩, ?_⟩
      have hatlas : EtaleAtlas (a0 ≫ pullback.snd i.hom.hom (homOfStrongTrans t)) := by
        have h := ha0.comp_iso (asIso (pullback.snd i.hom.hom (homOfStrongTrans t)))
        simpa using h
      have het : Etale (yoneda.preimage (a0 ≫ pullback.snd i.hom.hom (homOfStrongTrans t))) := by
        apply (MorphismProperty.relative_map_iff (F := yoneda) (P := @Etale)).mp
        rw [yoneda.map_preimage]
        exact hatlas.etale
      exact het
    exact hb ▸ key R.isAlgebraicSpace eR
  let P : Scheme.{0} := pullback fU gU
  let φp : AlgSpace.ofScheme.obj P ⟶ A.object.V :=
    AlgSpace.ofScheme.map (pullback.fst fU gU) ≫ A.chart.inv
  let φr : AlgSpace.ofScheme.obj P ⟶ B.object.V :=
    AlgSpace.ofScheme.map (pullback.snd fU gU) ≫ B.chart.inv
  have hφp : IsEtaleSpaceHom φp :=
    isEtaleSpaceHom_comp _ _
      ((isEtaleSpaceHom_iff _).2 (schemeMap_isRepresentableWith (pullback.fst fU gU) hfst'))
      (hiso A.chart.symm)
  let vC : (ofAlgSpace (AlgSpace.ofScheme.obj P)).toSchPseudofunctor.StrongTrans
      (sliceExtension F) :=
    (HodgeAtoms.Stack.ofPresheafHom φp.hom).vcomp A.object.v
  have hvC : IsRepresentableWith (HoldsViaSome @Etale) vC :=
    compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hφp) A.object.isEtale
  let Cobj : AlgebraicSpaceEtaleObject (sliceExtension F) :=
    ⟨AlgSpace.ofScheme.obj P, vC, hvC⟩
  let Cdata : SchemeChartEtaleObjectData (sliceExtension F) :=
    ⟨Cobj, P, Iso.refl _⟩
  let C : SchemeCharts(sliceExtension F) := Cdata
  have hinv_f : A.chart.inv ≫ f.hom.φ =
      AlgSpace.ofScheme.map fU ≫ X.chart.inv := by
    calc A.chart.inv ≫ f.hom.φ
        = (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom) ≫ X.chart.inv := by
          simp [Category.assoc]
      _ = AlgSpace.ofScheme.map fU ≫ X.chart.inv := by rw [← hfUmap]
  have hinv_g : B.chart.inv ≫ g.hom.φ =
      AlgSpace.ofScheme.map gU ≫ X.chart.inv := by
    calc B.chart.inv ≫ g.hom.φ
        = (B.chart.inv ≫ g.hom.φ ≫ X.chart.hom) ≫ X.chart.inv := by
          simp [Category.assoc]
      _ = AlgSpace.ofScheme.map gU ≫ X.chart.inv := by rw [← hgUmap]
  have hAlg : φp ≫ f.hom.φ = φr ≫ g.hom.φ := by
    calc φp ≫ f.hom.φ
        = AlgSpace.ofScheme.map (pullback.fst fU gU) ≫
            (A.chart.inv ≫ f.hom.φ) := Category.assoc ..
      _ = AlgSpace.ofScheme.map (pullback.fst fU gU) ≫
            (AlgSpace.ofScheme.map fU ≫ X.chart.inv) := by rw [hinv_f]
      _ = AlgSpace.ofScheme.map (pullback.fst fU gU ≫ fU) ≫ X.chart.inv := by
          rw [← Category.assoc, ← AlgSpace.ofScheme.map_comp]
      _ = AlgSpace.ofScheme.map (pullback.snd fU gU ≫ gU) ≫ X.chart.inv := by
          rw [pullback.condition]
      _ = φr ≫ g.hom.φ := by
          show AlgSpace.ofScheme.map (pullback.snd fU gU ≫ gU) ≫ X.chart.inv =
            (AlgSpace.ofScheme.map (pullback.snd fU gU) ≫ B.chart.inv) ≫ g.hom.φ
          rw [AlgSpace.ofScheme.map_comp]
          simp only [Category.assoc, ← hinv_g]
  have hpres : φp.hom ≫ f.hom.φ.hom = φr.hom ≫ g.hom.φ.hom :=
    congrArg InducedCategory.Hom.hom hAlg
  let stepL : @Iso ((Pseudofunctor.ofPresheaf (AlgSpace.ofScheme.obj P).obj) ⟶
      sliceExtension F) _
      ((HodgeAtoms.Stack.ofPresheafHom φp.hom).vcomp A.object.v)
      ((HodgeAtoms.Stack.ofPresheafHom φp.hom).vcomp
        ((CategoryTheory.Pseudofunctor.ofPresheafMap f.hom.φ.hom).vcomp X.object.v)) :=
    { hom := Pseudofunctor.StrongTrans.whiskerLeft _ f.hom.iso.hom
      inv := Pseudofunctor.StrongTrans.whiskerLeft _ f.hom.iso.inv
      hom_inv_id := by
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        ext x
        simp [Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          CategoryTheory.Functor.whiskerLeft_app]
        exact congrArg (fun Γ => Γ.as.app T |>.toNatTrans.app _) (Iso.hom_inv_id f.hom.iso)
      inv_hom_id := by
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        ext x
        simp [Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          CategoryTheory.Functor.whiskerLeft_app]
        exact congrArg (fun Γ => Γ.as.app T |>.toNatTrans.app _) (Iso.inv_hom_id f.hom.iso) }
  let stepR : @Iso ((Pseudofunctor.ofPresheaf (AlgSpace.ofScheme.obj P).obj) ⟶
      sliceExtension F) _
      ((HodgeAtoms.Stack.ofPresheafHom φr.hom).vcomp
        ((CategoryTheory.Pseudofunctor.ofPresheafMap g.hom.φ.hom).vcomp X.object.v))
      ((HodgeAtoms.Stack.ofPresheafHom φr.hom).vcomp B.object.v) :=
    { hom := Pseudofunctor.StrongTrans.whiskerLeft _ g.hom.iso.inv
      inv := Pseudofunctor.StrongTrans.whiskerLeft _ g.hom.iso.hom
      hom_inv_id := by
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        ext x
        simp [Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          CategoryTheory.Functor.whiskerLeft_app]
        exact congrArg (fun Γ => Γ.as.app T |>.toNatTrans.app _) (Iso.inv_hom_id g.hom.iso)
      inv_hom_id := by
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        ext x
        simp [Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          CategoryTheory.Functor.whiskerLeft_app]
        exact congrArg (fun Γ => Γ.as.app T |>.toNatTrans.app _) (Iso.hom_inv_id g.hom.iso) }
  let stepM : @Iso ((Pseudofunctor.ofPresheaf (AlgSpace.ofScheme.obj P).obj) ⟶
      sliceExtension F) _
      (((HodgeAtoms.Stack.ofPresheafHom φp.hom).vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap f.hom.φ.hom)).vcomp X.object.v)
      (((HodgeAtoms.Stack.ofPresheafHom φr.hom).vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap g.hom.φ.hom)).vcomp X.object.v) :=
    { hom := Pseudofunctor.StrongTrans.whiskerRight
        (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hpres).hom _
      inv := Pseudofunctor.StrongTrans.whiskerRight
        (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hpres).inv _
      hom_inv_id := by
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        ext x
        simp [Pseudofunctor.StrongTrans.whiskerRight_as_app,
          CategoryTheory.Functor.whiskerRight_app]
        rw [← Functor.map_comp,
          show ((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hpres).hom.as.app T).toNatTrans.app x ≫
            ((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hpres).inv.as.app T).toNatTrans.app x = 𝟙 _ from
          congrArg (fun Γ => (Γ.as.app T).toNatTrans.app x)
            (Iso.hom_inv_id (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hpres))]
        simp <;> rfl
      inv_hom_id := by
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        ext x
        simp [Pseudofunctor.StrongTrans.whiskerRight_as_app,
          CategoryTheory.Functor.whiskerRight_app]
        rw [← Functor.map_comp,
          show ((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hpres).inv.as.app T).toNatTrans.app x ≫
            ((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hpres).hom.as.app T).toNatTrans.app x = 𝟙 _ from
          congrArg (fun Γ => (Γ.as.app T).toNatTrans.app x)
            (Iso.inv_hom_id (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hpres))]
        simp <;> rfl }
  let assoc1 : @Iso ((Pseudofunctor.ofPresheaf (AlgSpace.ofScheme.obj P).obj) ⟶
      sliceExtension F) _
      ((HodgeAtoms.Stack.ofPresheafHom φp.hom).vcomp
        ((CategoryTheory.Pseudofunctor.ofPresheafMap f.hom.φ.hom).vcomp X.object.v))
      (((HodgeAtoms.Stack.ofPresheafHom φp.hom).vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap f.hom.φ.hom)).vcomp X.object.v) :=
    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.Stack.ofPresheafHom φp.hom)
      (CategoryTheory.Pseudofunctor.ofPresheafMap f.hom.φ.hom) X.object.v).symm
  let assoc2 : @Iso ((Pseudofunctor.ofPresheaf (AlgSpace.ofScheme.obj P).obj) ⟶
      sliceExtension F) _
      (((HodgeAtoms.Stack.ofPresheafHom φr.hom).vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap g.hom.φ.hom)).vcomp X.object.v)
      ((HodgeAtoms.Stack.ofPresheafHom φr.hom).vcomp
        ((CategoryTheory.Pseudofunctor.ofPresheafMap g.hom.φ.hom).vcomp X.object.v)) :=
    Pseudofunctor.StrongTrans.associator (HodgeAtoms.Stack.ofPresheafHom φr.hom)
      (CategoryTheory.Pseudofunctor.ofPresheafMap g.hom.φ.hom) X.object.v
  let iso_r : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj P)).toSchPseudofunctor ⟶
      sliceExtension F) _ vC
      ((HodgeAtoms.Stack.ofPresheafHom φr.hom).vcomp B.object.v) :=
    stepL ≪≫ assoc1 ≪≫ stepM ≪≫ assoc2 ≪≫ stepR
  let pHom : EtaleSiteHom Cobj A.object := ⟨φp, Iso.refl _⟩
  let rHom : EtaleSiteHom Cobj B.object := ⟨φr, iso_r⟩
  let p : C ⟶ A := ⟨pHom⟩
  let r : C ⟶ B := ⟨rHom⟩
  have hαcomp : ∀ {U V W : AlgebraicSpaceEtaleObject (sliceExtension F)}
      (a : U ⟶ V) (b : V ⟶ W) (T : Scheme.{0}ᵒᵖ) (x : U.V.obj.obj T),
      (a ≫ b).α T x = a.α T x ≪≫ b.α T (a.φ.hom.app T x) := by
    intro U V W a b T x
    apply Iso.ext
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (a ≫ b).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk x)) =
      ((a.α T x) ≪≫ (b.α T (a.φ.hom.app T x))).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  refine ⟨C, p, r, ?_, ?_⟩
  · apply InducedCategory.hom_ext
    rw [InducedCategory.comp_hom, InducedCategory.comp_hom]
    apply EtaleSiteHom.ext_α
    · show φp ≫ f.hom.φ = φr ≫ g.hom.φ
      exact hAlg
    · intro T x
      have hpt : f.hom.φ.hom.app T (φp.hom.app T x) =
          g.hom.φ.hom.app T (φr.hom.app T x) := by
        have h := congrArg (fun α : AlgSpace.ofScheme.obj P ⟶ X.object.V =>
          α.hom.app T x) hAlg
        exact h
      rw [hαcomp, hαcomp]
      have hpα : pHom.α T x = Iso.refl (((A.object.v).app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (φp.hom.app T x)))) := by
        apply Iso.ext
        simp [pHom, EtaleSiteHom.α, Pseudofunctor.StrongTrans.isoApp_hom] <;> rfl
      have happφp : ((HodgeAtoms.Stack.ofPresheafHom φp.hom).app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk x)) =
          ULift.up (Discrete.mk (φp.hom.app T x)) := rfl
      have happφr : ((HodgeAtoms.Stack.ofPresheafHom φr.hom).app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk x)) =
          ULift.up (Discrete.mk (φr.hom.app T x)) := rfl
      have hrα : (rHom.α T x).hom = (f.hom.α T (φp.hom.app T x)).hom ≫
          (X.object.v.app ⟨T⟩).toFunctor.map
            (⟨hpt⟩ : ULift.up (Discrete.mk (f.hom.φ.hom.app T (φp.hom.app T x))) ⟶
              ULift.up (Discrete.mk (g.hom.φ.hom.app T (φr.hom.app T x)))) ≫
          (g.hom.α T (φr.hom.app T x)).inv := by
        have hαhom_r : (rHom.α T x).hom =
            (iso_r.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
          congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
            (Pseudofunctor.StrongTrans.isoApp_hom iso_r ⟨T⟩)
        have hαhom_f : (f.hom.α T (φp.hom.app T x)).hom =
            (f.hom.iso.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk (φp.hom.app T x))) :=
          congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk (φp.hom.app T x))))
            (Pseudofunctor.StrongTrans.isoApp_hom f.hom.iso ⟨T⟩)
        have hαinv_g : (g.hom.α T (φr.hom.app T x)).inv =
            (g.hom.iso.inv.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk (φr.hom.app T x))) :=
          congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk (φr.hom.app T x))))
            (Pseudofunctor.StrongTrans.isoApp_inv g.hom.iso ⟨T⟩)
        rw [hαhom_r]
        simp only [iso_r, stepL, assoc1, stepM, assoc2, stepR, Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.associator,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app,
          Pseudofunctor.StrongTrans.isoMk_inv_as_app,
          Cat.associator_hom, Cat.associator_inv, Cat.Hom₂.id_app]
        have hf1 : (f.hom.iso.hom.as.app ⟨T⟩).toNatTrans.app
              (((HodgeAtoms.Stack.ofPresheafHom φp.hom).app ⟨T⟩).toFunctor.obj
                (ULift.up (Discrete.mk x))) =
            (f.hom.α T (φp.hom.app T x)).hom := hαhom_f.symm
        have hg5 : (g.hom.iso.inv.as.app ⟨T⟩).toNatTrans.app
              (((HodgeAtoms.Stack.ofPresheafHom φr.hom).app ⟨T⟩).toFunctor.obj
                (ULift.up (Discrete.mk x))) =
            (g.hom.α T (φr.hom.app T x)).inv := hαinv_g.symm
        rw [hf1, hg5]
        have hd : ((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hpres).hom.as.app
              ⟨T⟩).toNatTrans.app (ULift.up.{1, 0} (Discrete.mk x)) =
            (⟨hpt⟩ : ULift.up.{1, 0} (Discrete.mk (f.hom.φ.hom.app T (φp.hom.app T x))) ⟶
              ULift.up.{1, 0} (Discrete.mk (g.hom.φ.hom.app T (φr.hom.app T x)))) :=
          Subsingleton.elim _ _
        rw [hd]
        show (f.hom.α T (φp.hom.app T x)).hom ≫ 𝟙 _ ≫
            (X.object.v.app ⟨T⟩).toFunctor.map
              (⟨hpt⟩ : ULift.up (Discrete.mk (f.hom.φ.hom.app T (φp.hom.app T x))) ⟶
                ULift.up (Discrete.mk (g.hom.φ.hom.app T (φr.hom.app T x)))) ≫
            𝟙 _ ≫ (g.hom.α T (φr.hom.app T x)).inv =
          (f.hom.α T (φp.hom.app T x)).hom ≫
            (X.object.v.app ⟨T⟩).toFunctor.map
              (⟨hpt⟩ : ULift.up (Discrete.mk (f.hom.φ.hom.app T (φp.hom.app T x))) ⟶
                ULift.up (Discrete.mk (g.hom.φ.hom.app T (φr.hom.app T x)))) ≫
            (g.hom.α T (φr.hom.app T x)).inv
        simp only [Category.id_comp, Category.comp_id, Category.assoc]
      simp only [Iso.trans_hom]
      rw [hpα, hrα]
      simp! [happφp, happφr,
        show (f.hom.α T ((p.hom.φ.hom.app T) x)) =
          f.hom.α T ((φp.hom.app T) x) from rfl,
        show (g.hom.α T ((r.hom.φ.hom.app T) x)) =
          g.hom.α T ((φr.hom.app T) x) from rfl,
        Iso.refl_hom, Category.id_comp, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Functor.map_id, eqToHom_map]
      have hmap_eq : ((X.object.v.app ⟨T⟩).toFunctor.map
            (⟨hpt⟩ : ULift.up (Discrete.mk (f.hom.φ.hom.app T ((φp.hom.app T) x))) ⟶
              ULift.up (Discrete.mk (g.hom.φ.hom.app T ((φr.hom.app T) x))))) =
          eqToHom (congrArg (fun pt => (X.object.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk pt))) hpt) := by
        have h2 : (⟨hpt⟩ : ULift.up.{1, 0} (Discrete.mk (f.hom.φ.hom.app T ((φp.hom.app T) x))) ⟶
              ULift.up.{1, 0} (Discrete.mk (g.hom.φ.hom.app T ((φr.hom.app T) x)))) =
            eqToHom (congrArg (fun pt => ULift.up.{1, 0} (Discrete.mk pt)) hpt) := rfl
        rw [h2, eqToHom_map]
      rw [hmap_eq]
      have key : ∀ {Y Z : ((sliceExtension F).obj ⟨T⟩)} (p : Y = Z)
          {W : ((sliceExtension F).obj ⟨T⟩)} (f : W ⟶ Y), (f ≫ eqToHom p) ≍ f := by
        intro Y Z p W f
        cases p
        simp only [eqToHom_refl, Category.comp_id]
        exact HEq.refl _
      exact HEq.trans (heq_of_eq (Category.id_comp _))
        (key (congrArg (fun pt => (X.object.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk pt))) hpt)
          ((f.hom.α T ((φp.hom.app T) x)).hom)).symm
  · intro W u v huv
    let uU : W.left ⟶ A.U := u.left ≫ eqToHom (hobj A)
    let vU : W.left ⟶ B.U := v.left ≫ eqToHom (hobj B)
    have hu : uU ≫ fU = vU ≫ gU := by
      have h := congrArg (fun α => α.left) huv
      change u.left ≫
          ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map f).left =
        v.left ≫
          ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map g).left at h
      rw [hmap, hmap] at h
      have h2 := congrArg (· ≫ eqToHom (hobj X)) h
      show (u.left ≫ eqToHom (hobj A)) ≫ fU = (v.left ≫ eqToHom (hobj B)) ≫ gU
      simpa [Category.assoc] using h2
    let wU : W.left ⟶ P := pullback.lift uU vU hu
    have hwUfst : wU ≫ pullback.fst fU gU = uU := pullback.lift_fst uU vU hu
    have hscheme_p : AlgSpace.ofScheme.preimage (C.chart.inv ≫ p.hom.φ ≫ A.chart.hom) =
        pullback.fst fU gU := by
      apply AlgSpace.ofScheme.map_injective
      rw [AlgSpace.ofScheme.map_preimage]
      show (Iso.refl _).inv ≫
          (AlgSpace.ofScheme.map (pullback.fst fU gU) ≫ A.chart.inv) ≫ A.chart.hom =
        AlgSpace.ofScheme.map (pullback.fst fU gU)
      simp [Category.assoc]
    have hmap_p : ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map p).left =
        eqToHom (hobj C) ≫ pullback.fst fU gU ≫ eqToHom (hobj A).symm := by
      rw [hmap, hscheme_p]
    let wU' : W.left ⟶
        ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj C).left :=
      wU ≫ eqToHom (hobj C).symm
    let w : W ⟶ (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj C :=
      Over.homMk wU' (by
        have hCp : ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj C).hom =
            eqToHom (hobj C) ≫ pullback.fst fU gU ≫ eqToHom (hobj A).symm ≫
              ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj A).hom := by
          rw [← ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map p).w,
            hmap_p]
          simp only [Category.assoc]
        calc wU' ≫ ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj C).hom
            = wU ≫ pullback.fst fU gU ≫ eqToHom (hobj A).symm ≫
                ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj A).hom := by
              rw [show wU' = wU ≫ eqToHom (hobj C).symm from rfl]
              calc (wU ≫ eqToHom (hobj C).symm) ≫
                    ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj C).hom
                  = (wU ≫ eqToHom (hobj C).symm) ≫
                      (eqToHom (hobj C) ≫ pullback.fst fU gU ≫ eqToHom (hobj A).symm ≫
                        ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj A).hom) :=
                    congrArg (fun t => (wU ≫ eqToHom (hobj C).symm) ≫ t) hCp
                _ = wU ≫ pullback.fst fU gU ≫ eqToHom (hobj A).symm ≫
                      ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj A).hom := by
                    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          _ = uU ≫ eqToHom (hobj A).symm ≫
                ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj A).hom := by
              simp only [← Category.assoc, hwUfst]
          _ = W.hom := by
              show (u.left ≫ eqToHom (hobj A)) ≫ eqToHom (hobj A).symm ≫
                ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj A).hom =
                W.hom
              simp [Category.assoc, u.w])
    refine ⟨w, ?_⟩
    ext
    show wU' ≫ ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).map p).left =
      u.left
    rw [show wU' = wU ≫ eqToHom (hobj C).symm from rfl, hmap_p]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, hwUfst]
    show (u.left ≫ eqToHom (hobj A)) ≫ eqToHom (hobj A).symm = u.left
    rw [Category.assoc, eqToHom_trans]
    exact Category.comp_id _

end HodgeAtoms.Stack
