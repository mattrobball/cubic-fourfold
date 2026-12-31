module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import Mathlib.CategoryTheory.Sites.Point.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
import Mathlib.CategoryTheory.Filtered.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_scheme_basechange
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

set_option backward.isDefEq.respectTransparency false in
/-- Geometric factorization: a pair of algebraic-space maps to two étale charts whose
composites to the stack are isomorphic factors through the fibre-product presheaf, with the
specified isomorphism as the tautological component. -/
private theorem chartFibrePresheafFactorPair {Z : SchPseudofunctor.{u}}
    (U₁ U₂ : AlgebraicSpaceEtaleObject Z) {W : AlgSpace.{u}}
    (w₁ : W ⟶ U₁.V) (w₂ : W ⟶ U₂.V)
    (e : HodgeAtoms.Stack.ofPresheafHom w₁.hom ≫ U₁.v ≅
      HodgeAtoms.Stack.ofPresheafHom w₂.hom ≫ U₂.v) :
    ∃ lift : W.obj ⟶ chartFibrePresheaf U₁ U₂,
      lift ≫ chartFibreFst U₁ U₂ = w₁.hom ∧
      lift ≫ chartFibreSnd U₁ U₂ = w₂.hom ∧
      ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W.obj.obj T), HEq (lift.app T x).iso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨T⟩)).app
          (ULift.up (Discrete.mk x))) := by
  refine ⟨{
    app T := TypeCat.ofHom fun x =>
      (⟨Discrete.mk (w₁.hom.app T x), Discrete.mk (w₂.hom.app T x),
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨T⟩)).app
          (ULift.up (Discrete.mk x))⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨T⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨T⟩).toFunctor))
    naturality {T T'} w := by
      ext x
      let c : CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨T⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨T⟩).toFunctor) :=
        ⟨Discrete.mk (w₁.hom.app T x), Discrete.mk (w₂.hom.app T x),
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨T⟩)).app
            (ULift.up (Discrete.mk x))⟩
      have hiso := twoFibreProduct_map_obj_iso_hom.{u, u + 1} U₁.v U₂.v w
        (⟨ULift.up c.fst, ULift.up c.snd, c.iso⟩ :
          CategoricalPullback (U₁.v.app ⟨T⟩).toFunctor (U₂.v.app ⟨T⟩).toFunctor)
      refine categoricalPullback_small_eq_of_hom
        (c := (⟨Discrete.mk (w₁.hom.app T' (W.obj.map w x)),
            Discrete.mk (w₂.hom.app T' (W.obj.map w x)),
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨T'⟩)).app
              (ULift.up (Discrete.mk (W.obj.map w x)))⟩ :
          CategoricalPullback
            (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨T'⟩).toFunctor)
            (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨T'⟩).toFunctor)))
        (d := (fun q : CategoricalPullback (U₁.v.app ⟨T'⟩).toFunctor
              (U₂.v.app ⟨T'⟩).toFunctor =>
            (⟨q.fst.down, q.snd.down, q.iso⟩ :
              CategoricalPullback
                (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨T'⟩).toFunctor)
                (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨T'⟩).toFunctor)))
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v w).obj
            (⟨ULift.up c.fst, ULift.up c.snd, c.iso⟩ :
              CategoricalPullback (U₁.v.app ⟨T⟩).toFunctor (U₂.v.app ⟨T⟩).toFunctor)))
        ⟨⟨by exact NatTrans.naturality_apply w₁.hom w x⟩,
          ⟨by exact NatTrans.naturality_apply w₂.hom w x⟩, ?_⟩
      refine Eq.trans (congrArg (_ ≫ ·) hiso) ?_
      have hαhom : ∀ (A : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
          (y : (Pseudofunctor.ofPresheaf.{u + 1} W.obj).obj ⟨A⟩),
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨A⟩)).app y).hom =
            (e.hom.as.app ⟨A⟩).toNatTrans.app y := by
        intro A y
        simp only [Iso.app_hom, Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom]
      have hE := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
        (e.hom.as.naturality w.toLoc)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app, Category.assoc] at hE
      simp only [← Category.assoc] at hE
      simp only [c, CategoryTheory.Functor.comp_map, CategoryTheory.ULift.upFunctor_map,
        ← Category.assoc]
      rw [hαhom T (ULift.up (Discrete.mk x)),
        hαhom T' (ULift.up (Discrete.mk (W.obj.map w x)))]
      have hnat2 : (U₂.v.naturality w.toLoc).hom.toNatTrans.app
            (((HodgeAtoms.Stack.ofPresheafHom w₂.hom).app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk x))) ≫
          (U₂.v.naturality w.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk (w₂.hom.app T x))) = 𝟙 _ :=
        congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk (w₂.hom.app T x))))
          (U₂.v.naturality w.toLoc).hom_inv_id
      refine Eq.trans (congrArg (· ≫ _) hE.symm) ?_
      simp only [Category.assoc, hnat2]
      refine Eq.trans (congrArg _ (Category.comp_id _)) ?_
      exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
  }, ?_, ?_, ?_⟩
  · ext T x
    rfl
  · ext T x
    rfl
  · intro T x
    exact heq_of_eq rfl

/-- The fibre product presheaf of two étale charts of a pseudofunctor on schemes is an
algebraic space, and its first projection followed by the first chart map is representable
by algebraic spaces with étale projections: the data of the chart fibre product as an object
of the small étale site. No Deligne--Mumford hypothesis is needed. -/
private theorem chartFibrePresheaf_etaleChartData {Z : SchPseudofunctor.{u}}
    (U₁ U₂ : AlgebraicSpaceEtaleObject Z) :
    ∃ hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂),
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale)
        (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ Z from
          HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
            (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ Z)) := by
  have hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂) :=
    isAlgebraicSpace_of_relative (chartFibreFst U₁ U₂) U₁.V.property (fun T t => by
      obtain ⟨Y, k, q, hpb⟩ := chartFibreFst_schemeBaseChange U₁ U₂ T t
      exact ⟨Y.obj, k, q, hpb, Y.property⟩)
  exact ⟨hW, compositionRepresentableEtale _ _
    ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale U₁ U₂ hW)) U₁.isEtale⟩

/-- Two chart-lifts over the same total-site object and the same point element have a
common refinement over that object: the fibre product of their two étale charts, with the
lift induced by the two given lifts and the comparison of their 2-cells over `X`.
Proof recovered from claude-1216-722h (o21 WIP a2d065190e6); the factorization cell is
supplied by the Stackusers return 22883 API lemma `chartFibreObject_lift_cell`. -/
private theorem chartLiftPairSameTotal (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))
    (x : p.fiber.obj U) (V₁ V₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (l₁ : relativeCechEtaleLift hS f hf a U V₁) (l₂ : relativeCechEtaleLift hS f hf a U V₂) :
    ∃ k₃ : ChartLift hS f hf a p,
      Nonempty ((⟨U, x, V₁, l₁⟩ : ChartLift hS f hf a p) ⟶ k₃) ∧
        Nonempty ((⟨U, x, V₂, l₂⟩ : ChartLift hS f hf a p) ⟶ k₃) := by
  obtain ⟨hW, hv⟩ := chartFibrePresheaf_etaleChartData V₁ V₂
  let V₃ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := chartFibreObject hW hv
  let π₁ : V₃ ⟶ V₁ := chartFibreProj₁ hW hv
  let π₂ : V₃ ⟶ V₂ := chartFibreProj₂ hW hv
  obtain ⟨lift, hl₁, hl₂, hiso⟩ := chartFibrePresheafFactorPair V₁ V₂ l₁.liftedMap
    l₂.liftedMap (l₁.comparison.symm ≪≫ l₂.comparison)
  obtain ⟨l₃, h₁, h₂, hc⟩ := chartFibreObject_lift_cell hW hv
    ((SimplicialSpaceEtaleSite.source).map (𝟙 U)) l₁.liftedMap l₂.liftedMap _ lift hl₁ hl₂ hiso
  have sq₁ : (SimplicialSpaceEtaleSite.source).map (𝟙 U) ≫ l₁.liftedMap = l₃ ≫ π₁.φ :=
    ObjectProperty.hom_ext _ h₁.symm
  have sq₂ : (SimplicialSpaceEtaleSite.source).map (𝟙 U) ≫ l₂.liftedMap = l₃ ≫ π₂.φ :=
    ObjectProperty.hom_ext _ h₂.symm
  have hx : p.fiber.map (𝟙 U) x = x := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  let B₁ := relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 U) ≪≫
    Bicategory.whiskerLeftIso
      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom)
      l₁.comparison ≪≫ (Bicategory.associator _ _ _).symm
  let B₂ := relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 U) ≪≫
    Bicategory.whiskerLeftIso
      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom)
      l₂.comparison ≪≫ (Bicategory.associator _ _ _).symm
  let T₁ := Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom l₃.hom) π₁.iso ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso
      (show (HodgeAtoms.Stack.ofPresheafHom l₃.hom ≫
            HodgeAtoms.Stack.ofPresheafHom π₁.φ.hom) ≅
          (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom ≫
            HodgeAtoms.Stack.ofPresheafHom l₁.liftedMap.hom) from
        CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq h₁)
      (V₁.v : (ofAlgSpace V₁.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  let T₂ := Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom l₃.hom) π₂.iso ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso
      (show (HodgeAtoms.Stack.ofPresheafHom l₃.hom ≫
            HodgeAtoms.Stack.ofPresheafHom π₂.φ.hom) ≅
          (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom ≫
            HodgeAtoms.Stack.ofPresheafHom l₂.liftedMap.hom) from
        CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq h₂)
      (V₂.v : (ofAlgSpace V₂.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  let k₃ : ChartLift hS f hf a p := ⟨U, x, V₃, ⟨l₃, B₁ ≪≫ T₁.symm⟩⟩
  have alg : ∀ {a b c₁ c₂ d : SchPseudofunctor.{u}} (m : a ⟶ b) (aug : a ⟶ d) (aug' : b ⟶ d)
      (k₁ : b ⟶ c₁) (k₂ : b ⟶ c₂) (v₁ : c₁ ⟶ d) (v₂ : c₂ ⟶ d)
      (n : aug ≅ m ≫ aug') (d₁ : aug' ≅ k₁ ≫ v₁) (d₂ : aug' ≅ k₂ ≫ v₂),
      (n ≪≫ Bicategory.whiskerLeftIso m d₁ ≪≫ (Bicategory.associator m k₁ v₁).symm) ≪≫
          Bicategory.associator m k₁ v₁ ≪≫ Bicategory.whiskerLeftIso m (d₁.symm ≪≫ d₂) ≪≫
          (Bicategory.associator m k₂ v₂).symm =
        n ≪≫ Bicategory.whiskerLeftIso m d₂ ≪≫ (Bicategory.associator m k₂ v₂).symm := by
    intro a b c₁ c₂ d m aug aug' k₁ k₂ v₁ v₂ n d₁ d₂
    ext
    simp
  have hC₂ : (B₁ ≪≫ T₁.symm) ≪≫ T₂ = B₂ :=
    (Iso.trans_assoc _ _ _).trans ((congrArg (B₁ ≪≫ ·) hc).trans
      (alg _ _ _ _ _ _ _ _ l₁.comparison l₂.comparison))
  let c₁ : chartLiftCommaObj hS f hf a p k₃ ⟶
      chartLiftCommaObj hS f hf a p ⟨U, x, V₁, l₁⟩ :=
    { left := ⟨𝟙 U, hx⟩, right := π₁, w := sq₁ }
  let c₂ : chartLiftCommaObj hS f hf a p k₃ ⟶
      chartLiftCommaObj hS f hf a p ⟨U, x, V₂, l₂⟩ :=
    { left := ⟨𝟙 U, hx⟩, right := π₂, w := sq₂ }
  let r₁ : chartLiftHom hS f hf a ⟨U, x, V₁, l₁⟩ k₃ :=
    ⟨⟨c₁.op⟩, (Iso.trans_assoc B₁ T₁.symm T₁).trans
      ((congrArg (Iso.trans B₁) (Iso.symm_self_id T₁)).trans (Iso.trans_refl B₁))⟩
  let r₂ : chartLiftHom hS f hf a ⟨U, x, V₂, l₂⟩ k₃ := ⟨⟨c₂.op⟩, hC₂⟩
  exact ⟨k₃, ⟨r₁⟩, ⟨r₂⟩⟩

/-- Any two chart-lifts admit a common refinement: a chart-lift with a morphism from each of
the two given chart-lifts to it. -/
@[blueprint "relative_cotangent_stalk_chart_lift_pair_common_refinement"]
theorem chartLiftPairCommonRefinement (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ∀ k₁ k₂ : ChartLift hS f hf a p, ∃ k₃ : ChartLift hS f hf a p,
      Nonempty (k₁ ⟶ k₃) ∧ Nonempty (k₂ ⟶ k₃) := by
  intro k₁ k₂
  let F := chartLiftFunctor hS f hf a p
  obtain ⟨d, b₁, b₂, -⟩ := IsFilteredOrEmpty.cocone_objs (F.obj k₁) (F.obj k₂)
  obtain ⟨k₁', t₁, h₁, -⟩ := chartLiftFunctor_exists_map_eq hS f hf a k₁ d b₁
  obtain ⟨k₂', t₂, h₂, -⟩ := chartLiftFunctor_exists_map_eq hS f hf a k₂ d b₂
  obtain ⟨U₁, x₁, V₁, l₁⟩ := k₁'
  obtain ⟨U₂, x₂, V₂, l₂⟩ := k₂'
  rw [chartLiftFunctor_obj] at h₁ h₂
  subst h₁
  have h := Opposite.op_injective h₂
  cases h
  obtain ⟨k₃, ⟨r₁⟩, ⟨r₂⟩⟩ := chartLiftPairSameTotal hS f hf a p U₁ x₁ V₁ V₂ l₁ l₂
  exact ⟨k₃, ⟨t₁ ≫ r₁⟩, ⟨t₂ ≫ r₂⟩⟩

end HodgeAtoms.Stack
