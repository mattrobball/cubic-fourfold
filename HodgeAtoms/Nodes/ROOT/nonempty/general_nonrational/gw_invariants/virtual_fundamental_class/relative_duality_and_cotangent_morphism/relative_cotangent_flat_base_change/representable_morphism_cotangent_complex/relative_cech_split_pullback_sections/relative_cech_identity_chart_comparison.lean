module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_vertical_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_lift_combination_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_sections_of_vertical

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

set_option autoImplicit false

universe u

/-- Identity chart comparison for the module pullback along the relative Čech
augmentation: there is a family of lift identifications `e` such that, for every
small étale module `M` on `X` and every étale chart `W` over `X`, sections of `M`
over `W` identify with identity-chart sections of `M|_W`, and sections of `ε* M`
at any total chart `U` equipped with a lift `p` to `W` identify with identity-chart
sections of `p.liftedMap* (M|_W)`, intertwining the adjunction pullback map `pb`
with `spSectionPullback` along `p.liftedMap` and total-site restriction along
any arrow `d : E ⟶ U` with `spSectionPullback` along `d.hom.left`. -/
@[blueprint "relative_cech_identity_chart_comparison"]
theorem relativeCechIdentityChartComparison
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let P := relativeCechEtalePullbackRepresentable hS f hf a
    let ε := relativeCotangentAugmentation hS f hf a hX
    let J := etaleTopology X.toSchPseudofunctor
    let O := structureSheafCommRing X.toSchPseudofunctor
    let R := SimplicialSpaceEtaleSite.structureSheaf D
    ∃ e : ∀ W, (ε.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj ≅ P W,
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf O))
        (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
      let N := (modulePullback O R ε).obj M
      let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})
      let B := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose (SimplicialSpaceEtaleSite.topology D) (forget AddCommGrpCat.{u + 1})).obj N
      let μ := (modulePullbackDirectImageAdjunction O R ε).unit.app M
      let h := Functor.congr_obj (moduleDirectImage_comp_underlying (R := O) (S := R) ε) N
      let η := F.map μ ≫ eqToHom h
      let tr := ((ε.geometric.adj.homEquiv
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W)) B).trans
        (((sheafificationAdjunction J (Type (u + 1))).homEquiv
          (yoneda.obj W) (ε.geometric.R.obj B)).trans yonedaEquiv)).symm
      let MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W.V)) :=
        (restrictChartFunctor hX W).obj M
      ∃ (eW : (F.obj M).obj.obj (op W) ≃ chartSections MW)
        (eU : ∀ (U : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U W),
          B.obj.obj (op U) ≃ chartSections ((spModPbDef p.liftedMap).obj MW)),
        (∀ (U : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U W)
          (x : (F.obj M).obj.obj (op W)),
          eU U p (((e W).inv ≫ (tr (η.hom.app (op W) x)).hom).app (op U) p) =
            spSectionPullbackDef p.liftedMap (M := MW) (eW x)) ∧
        (∀ (U E : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U W)
          (d : E ⟶ U),
          ∃ hd : d.hom.left ≫ p.liftedMap = ((P W).map d.op p).liftedMap,
            ∀ y : B.obj.obj (op U),
              eU E ((P W).map d.op p) (B.obj.map d.op y) =
                spCompApp MW d.hom.left hd (eU U p y)) := by
  let lifts := relativeCechLiftIdentification hS f hf a hX
  refine ⟨lifts, ?_⟩
  intro M W N F B μ h η tr MW
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1}
      (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let P := relativeCechEtalePullbackRepresentable hS f hf a
  have step := relativeCechVerticalChartSections hS f hf a hX M W
  let eW := step.choose
  let z := step.choose_spec.choose
  have levels := step.choose_spec.choose_spec
  let e := fun U : SimplicialSpaceEtaleSite D => (levels U.obj.right).choose U rfl
  let pb := fun (U : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U W)
      (x : (F.obj M).obj.obj (op W)) =>
    ((lifts W).inv ≫ (tr (η.hom.app (op W) x)).hom).app (op U) p
  have transport := chartSections_of_vertical B MW (P W) (fun _ p => p.liftedMap)
    (relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a)
  dsimp only [MW, P, D, B, N, tr, η, μ, h, F, lifts] at transport ⊢
  refine Exists.intro eW ?_
  refine transport (fun i => (levels i).choose) eW pb ?_ ?_ ?_
  · intro U p x
    exact (levels U.obj.right).choose_spec.1 U rfl p x
  · intro i
    exact (levels i).choose_spec.2.1
  · intro U E p d y
    have cover := relativeCechLiftCombinationCover hS f hf a hX M W U E p d y
    have hloc := cover.choose_spec.2
    refine ⟨cover.choose, cover.choose_spec.1, ?_⟩
    intro L b hb
    obtain ⟨hbdeg, G, j, c, hjdeg, sq, V, k, q, m, x, l, hj, hbc, hk, hy, hy'⟩ := hloc b hb
    refine ⟨hbdeg, G, j, c, hjdeg, sq, q.liftedMap ≫ k.φ,
      z G.obj.left V k q.liftedMap m x l, hk, ?_, ?_⟩
    · intro htj
      have hj' := (levels G.obj.right).choose_spec.2.2 G.obj.left V k q.liftedMap m x l
        G rfl ((P W).map j.op p) q (𝟙 _) hj (Category.id_comp _) htj
      exact (congrArg (e G ((P W).map j.op p)) hy).trans hj'
    · intro htc
      let pL := (P W).map b.op ((P W).map d.op p)
      have hc' := (levels L.obj.right).choose_spec.2.2 G.obj.left V k q.liftedMap m x l
        L rfl pL ((P V).map c.op q) c.hom.left hbc
          (relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a q c) htc
      exact (congrArg (e L pL) hy').trans hc'

end HodgeAtoms.Stack
