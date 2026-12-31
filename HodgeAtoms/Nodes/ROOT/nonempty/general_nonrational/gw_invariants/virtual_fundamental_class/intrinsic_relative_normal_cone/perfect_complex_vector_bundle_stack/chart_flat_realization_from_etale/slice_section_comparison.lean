module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_beta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_diagrams
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_structure_map

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits

universe w t s

set_option quotPrecheck false in
local notation "ŷ(" J ", " X ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj X)

set_option quotPrecheck false in
local notation "δ(" J ", " X ")" =>
  ((sheafificationAdjunction J (Type _)).unit.app (yoneda.obj X)).app (op X) (𝟙 X)

set_option quotPrecheck false in
local notation "|" F "|" => (sheafCompose _ (forget CommRingCat)).obj F

section Projection

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (Type w)] {U : C} [HasWeakSheafify (J.over U) (Type w)]

/-- The projection of a represented sheaf on a slice sends the tautological section to the
tautological section. -/
theorem chartSliceYonedaProjection_eval (B : Over U) :
    (chartSliceYonedaProjection J B).hom.app (op B) δ(J.over U, B) = δ(J, B.left) := by
  have h := (Equiv.eq_symm_apply _).1 ((Equiv.eq_symm_apply _).1 (chartSliceYonedaProjection_eq J B))
  refine Eq.trans ?_ h
  rw [Adjunction.homEquiv_unit, yonedaEquiv_comp]
  rfl

/-- The projections of represented sheaves on a slice are natural. -/
theorem chartSliceYonedaProjection_natural {B B' : Over U} (k : B' ⟶ B) :
    (presheafToSheaf (J.over U) (Type w)).map (yoneda.map k) ≫ chartSliceYonedaProjection J B =
      chartSliceYonedaProjection J B' ≫ (J.overPullback (Type w) U).map
        ((presheafToSheaf J (Type w)).map (yoneda.map k.left)) := by
  refine (bijective_eval_sheafify_yoneda B' _).1 ?_
  refine (eval_sheafify_yoneda_map k _).trans ?_
  refine (congrArg _ (chartSliceYonedaProjection_eval J B)).trans ?_
  refine Eq.trans ?_ (congrArg (((presheafToSheaf J (Type w)).map (yoneda.map k.left)).hom.app
    (op B'.left)) (chartSliceYonedaProjection_eval J B')).symm
  have h := eval_sheafify_yoneda_map k.left (𝟙 ŷ(J, B.left))
  rw [Category.comp_id] at h
  exact h.symm

end Projection

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
  {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
  {v : Sheaf.RingedToposMorphism R T}
  (d : v.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙
      (Functor.whiskeringLeft _ _ _).obj p.op ≅
    sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
  (W : E)
  [HasWeakSheafify (J.over (p.obj W)) (Type w)]
  [HasWeakSheafify (K.over (q.obj W)) (Type w)]
  [HasWeakSheafify (J.over (p.obj W)) AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over (q.obj W)) AddCommGrpCat.{w}]
  [(J.over (p.obj W)).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(K.over (q.obj W)).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- **Sections of direct images along the slice morphism.** For a slice morphism at the chart `W`,
the sections of the direct image of a sheaf over a chart `f : A ⟶ W` are the sections of the sheaf
over the image of `f`. This is natural in the sheaf and in `f`, and on the structure sheaf the
structure map of the slice morphism corresponds to that of the whole morphism. -/
theorem exists_sliceSectionIso
    (dat : ChartSliceData R T v (p.obj W) (q.obj W)
      (geometricChartComparison p q v.geometric d W)) :
    ∃ σ : ∀ {A : E} (f : A ⟶ W),
        dat.vA.geometric.R ⋙ sheafToPresheaf (J.over (p.obj W)) (Type w) ⋙
            (evaluation _ _).obj (op (Over.mk (p.map f))) ≅
          sheafToPresheaf (K.over (q.obj W)) (Type w) ⋙
            (evaluation _ _).obj (op (Over.mk (q.map f))),
      (∀ {A A' : E} (k : A' ⟶ A) (f : A ⟶ W) (f' : A' ⟶ W) (_ : k ≫ f = f')
        (kp : Over.mk (p.map f') ⟶ Over.mk (p.map f)) (_ : kp.left = p.map k)
        (kq : Over.mk (q.map f') ⟶ Over.mk (q.map f)) (_ : kq.left = q.map k)
        (G : Sheaf (K.over (q.obj W)) (Type w))
        (x : (dat.vA.geometric.R.obj G).obj.obj (op (Over.mk (p.map f)))),
        (σ f').hom.app G ((dat.vA.geometric.R.obj G).obj.map kp.op x) =
          G.obj.map kq.op ((σ f).hom.app G x)) ∧
      ∀ {A : E} (f : A ⟶ W) (x : R.obj.obj (op (p.obj A))),
        (σ f).hom.app |T.over (q.obj W)|
            ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              dat.vA.geometric).homEquiv (R.over (p.obj W)) (T.over (q.obj W))
                dat.vA.structureMap).hom.app (op (Over.mk (p.map f)))).hom x) =
          (d.hom.app |T|).app (op A)
            ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              v.geometric).homEquiv R T v.structureMap).hom.app (op (p.obj A))).hom x) := by
  have ex := fun (A : E) (f : A ⟶ W) => chartSliceRepresentableIso_at_chart p q d A W f dat
  choose ρ hρ0 using ex
  have hρ := fun (A : E) (f : A ⟶ W) =>
    ((isChartSliceRepresentableComparison_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 (hρ0 A f)).w
  have es := fun (A : E) (f : A ⟶ W) => exists_sectionIso dat.vA.geometric (ρ A f)
  choose σ hσ using es
  refine ⟨fun {A} f => σ A f, ?_, ?_⟩
  · intro A A' k f f' _ kp hkp kq hkq G x
    refine sectionIso_naturality dat.vA.geometric (ρ A f) (ρ A' f') (σ A f) (σ A' f')
      (hσ A f) (hσ A' f') kp kq ?_ G x
    have hn := slice_comparison_natural dat.eEt dat.eFl dat.square.toGeometricIso.alpha
      (geometricChartComparison p q v.geometric d A)
      (geometricChartComparison p q v.geometric d A')
      ((presheafToSheaf J (Type w)).map (yoneda.map (p.map k)))
      ((presheafToSheaf K (Type w)).map (yoneda.map (q.map k)))
      (geometricChartComparison_natural p q v.geometric d A' A k)
      (chartSliceYonedaProjection J (Over.mk (p.map f)))
      (chartSliceYonedaProjection J (Over.mk (p.map f')))
      (chartSliceYonedaProjection K (Over.mk (q.map f)))
      (chartSliceYonedaProjection K (Over.mk (q.map f')))
      (ρ A f).hom (ρ A' f').hom (hρ A f) (hρ A' f')
      ((presheafToSheaf _ (Type w)).map (yoneda.map kp))
      ((presheafToSheaf _ (Type w)).map (yoneda.map kq))
      ((chartSliceYonedaProjection_natural J kp).trans (by rw [hkp]))
      ((chartSliceYonedaProjection_natural K kq).trans (by rw [hkq]))
    exact (chartSliceYonedaProjection_isPullback K (Over.mk (q.map f))
      (dat.tFl ≫ dat.eFl.hom.app ŷ(K, q.obj W)) (fun A x => dat.hTautFl A x)).hom_ext hn
        (terminal.hom_ext _ _)
  · intro A f x
    haveI : IsIso (geometricChartComparison p q v.geometric d A) :=
      geometricChartComparison_isIso p q v.geometric d A
    let κv : v.geometric.L.obj |R| ⟶ |T| := (sheafCompose K (forget CommRingCat.{w})).map
      v.structureMap
    let κS : dat.vA.geometric.L.obj |R.over (p.obj W)| ⟶ |T.over (q.obj W)| :=
      (sheafCompose (K.over (q.obj W)) (forget CommRingCat.{w})).map dat.vA.structureMap
    obtain ⟨s0, rfl⟩ := (bijective_eval_sheafify_yoneda (p.obj A) |R|).2 x
    let c := inv (geometricChartComparison p q v.geometric d A)
    have hc : geometricChartComparison p q v.geometric d A ≫ c = 𝟙 _ := IsIso.hom_inv_id _
    have hR : (d.hom.app |T|).app (op A)
        ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          v.geometric).homEquiv R T v.structureMap).hom.app (op (p.obj A))).hom
            (s0.hom.app (op (p.obj A)) δ(J, p.obj A))) =
        (c ≫ v.geometric.L.map s0 ≫ κv).hom.app (op (q.obj A)) δ(K, q.obj A) := by
      have h1 := comparison_apply_eval p q v.geometric d A c hc |T|
        (s0 ≫ v.geometric.adj.homEquiv _ _ κv)
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
        ← forget_ringedInverseDirect_homEquiv] at h1
      exact h1
    let h : ŷ(J.over (p.obj W), Over.mk (p.map f)) ⟶
        dat.vA.geometric.R.obj |T.over (q.obj W)| :=
      (chartSliceYonedaProjection J (Over.mk (p.map f)) ≫
        (J.overPullback (Type w) (p.obj W)).map s0) ≫ dat.vA.geometric.adj.homEquiv _ _ κS
    have hx : (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        dat.vA.geometric).homEquiv (R.over (p.obj W)) (T.over (q.obj W))
          dat.vA.structureMap).hom.app (op (Over.mk (p.map f)))).hom
            (s0.hom.app (op (p.obj A)) δ(J, p.obj A)) =
        h.hom.app (op (Over.mk (p.map f))) δ(J.over (p.obj W), Over.mk (p.map f)) := by
      have h2 := congrArg (fun z => (dat.vA.geometric.adj.homEquiv _ _ κS).hom.app
        (op (Over.mk (p.map f))) (s0.hom.app (op (p.obj A)) z))
        (chartSliceYonedaProjection_eval J (Over.mk (p.map f)))
      refine Eq.trans ?_ h2.symm
      exact congrArg (fun z => z.hom.app (op (Over.mk (p.map f)))
        (s0.hom.app (op (p.obj A)) δ(J, p.obj A)))
        (forget_ringedInverseDirect_homEquiv dat.vA.geometric dat.vA.structureMap)
    refine (congrArg ((σ A f).hom.app |T.over (q.obj W)|) hx).trans ?_
    refine (hσ A f _ h).trans (Eq.trans ?_ hR.symm)
    have h3 : (ρ A f).inv ≫ (dat.vA.geometric.adj.homEquiv _ _).symm h =
        chartSliceYonedaProjection K (Over.mk (q.map f)) ≫
          (K.overPullback (Type w) (q.obj W)).map (c ≫ v.geometric.L.map s0 ≫ κv) := by
      have hκ : (dat.vA.geometric.adj.homEquiv
          ((J.overPullback (Type w) (p.obj W)).obj |R|) |T.over (q.obj W)|).symm
            (dat.vA.geometric.adj.homEquiv |R.over (p.obj W)| |T.over (q.obj W)| κS) = κS :=
        Equiv.symm_apply_apply (dat.vA.geometric.adj.homEquiv |R.over (p.obj W)| _) κS
      refine (congrArg ((ρ A f).inv ≫ ·) ((Adjunction.homEquiv_naturality_left_symm _ _ _).trans
        (congrArg (dat.vA.geometric.L.map (chartSliceYonedaProjection J (Over.mk (p.map f)) ≫
          (J.overPullback (Type w) (p.obj W)).map s0) ≫ ·) hκ))).trans ?_
      exact slice_comparison_structure dat.eEt dat.eFl dat.square.toGeometricIso.alpha
        (geometricChartComparison p q v.geometric d A) c hc
        (chartSliceYonedaProjection J (Over.mk (p.map f)))
        (chartSliceYonedaProjection K (Over.mk (q.map f))) (ρ A f) (hρ A f) s0 κv κS
        dat.structureMap_square
    refine (congrArg (fun z => z.hom.app (op (Over.mk (q.map f)))
      δ(K.over (q.obj W), Over.mk (q.map f))) h3).trans ?_
    exact congrArg ((c ≫ v.geometric.L.map s0 ≫ κv).hom.app (op (q.obj A)))
      (chartSliceYonedaProjection_eval K (Over.mk (q.map f)))

end HodgeAtoms.Stack
