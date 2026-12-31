module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleObject
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.def.stack_layer.space_representation_lift
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.LocalStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting.etale_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_cover_refinement_of_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a morphism `g : Y ⟶ Z` of Deligne-Mumford stacks, a chart `V` of `Z`, a chart
`W` of `Y`, a section pair `q` over `W` for `V`, and a global function `z` on `V`, the
sheafification of the pullback of `z` along `q` comes from the inverse image structure
sheaf along the induced ringed-topos morphism of `g` at `W`. -/
private theorem diagonalStructureMap_sectionPair_lift
    {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (q : ((sectionPairFunctor g hZ hY).obj V).obj.obj (Opposite.op W))
    (z : globalFunctions V.V.obj) :
    ∃ t, (inducedEtaleRingedToposMorphism g hZ hY).structureMap.hom.app
        (Opposite.op W) t =
      (toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (Opposite.op W)
        (globalFunctionsMap q.1.hom z) := by
  let φ := inducedEtaleRingedToposMorphism g hZ hY
  let F := sectionPairFunctor g hZ hY
  let S := structureSheafCommRing Z.toSchPseudofunctor
  let T := structureSheafCommRing Y.toSchPseudofunctor
  let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric
  let u := (toSheafify (etaleTopology Z.toSchPseudofunctor)
    (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V) z
  let w : F.obj V ⟶ (sheafCompose (etaleTopology Y.toSchPseudofunctor)
      (forget CommRingCat.{u + 1})).obj
      ((Sheaf.ringedInverseImage φ.geometric).obj S) :=
    (adj.unit.app S).hom.app (Opposite.op V) u
  refine ⟨w.hom.app (Opposite.op W) q, ?_⟩
  let β := structureSheafRingMap g hZ hY
  have h := (adj.homEquiv_unit S T ((adj.homEquiv S T).symm β)).symm.trans
    (Equiv.apply_symm_apply _ _)
  have hv := congrArg (fun m : S ⟶ (Sheaf.ringedDirectImage φ.geometric).obj T =>
    m.hom.app (Opposite.op V) u) h
  refine (congrArg (fun m : F.obj V ⟶
    (sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj T =>
    m.hom.app (Opposite.op W) q) hv).trans ?_
  let A' := structurePresheaf Z.toSchPseudofunctor
  let T' := (Sheaf.ringedDirectImage φ.geometric).obj T
  let sh := sheafificationAdjunction (etaleTopology Z.toSchPseudofunctor) CommRingCat.{u + 1}
  have eval (m : A' ⟶ T'.obj) :
      (((sh.homEquiv A' T').symm m).hom.app (Opposite.op V)) u = m.app (Opposite.op V) z :=
    congrArg (fun n : A' ⟶ T'.obj => n.app (Opposite.op V) z)
      (Equiv.apply_symm_apply (sh.homEquiv A' T') m)
  refine (congrArg (fun m : F.obj V ⟶
    (sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj T =>
    m.hom.app (Opposite.op W) q) (eval _)).trans ?_
  exact congrArg ((toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor)).app (Opposite.op W)) rfl

/-- The canonical section of the inverse-image structure sheaf at `W` determined by a
section pair `q` and a global function `z` on `V`: evaluation of the unit section of `z`
at `q`, packaged through `cotangentPulledBackRingSections` at the section of the inverse
image of the representable corresponding to `q`. -/
noncomputable def dmEtaleDiagonalChartSection {Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (q : ((sectionPairFunctor g hZ hY).obj V).obj.obj (Opposite.op W))
    (z : globalFunctions V.V.obj) :
    ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g hZ hY).geometric).obj
      (structureSheafCommRing Z.toSchPseudofunctor)).obj.obj (Opposite.op W) :=
  letI : CategoryTheory.Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts Z hZ
  letI : CategoryTheory.Limits.HasPullbacks (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Z.toSchPseudofunctor
  letI : CategoryTheory.Limits.PreservesLimitsOfShape (CategoryTheory.Discrete CategoryTheory.Limits.WalkingPair) (sectionPairFunctor g hZ hY) :=
    sectionPairFunctor_preservesBinaryProducts g hZ hY
  letI : CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingCospan (sectionPairFunctor g hZ hY) :=
    sectionPairFunctor_preservesPullbacks g hZ hY
  letI : CategoryTheory.Limits.HasColimitsOfSize.{u + 1, u + 1}
      (Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let hsieve : ∀ (c : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (S : Sieve c),
      S ∈ etaleTopology Z.toSchPseudofunctor c →
      Epi (CategoryTheory.Limits.Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor,
        {a : d ⟶ c // S.arrows a}) => (sectionPairFunctor g hZ hY).map i.2.1) := by
    intro c S hS
    have := sectionPair_coveringSieve_epi g hZ hY c S hS
    let reindex := CategoryTheory.Limits.Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
      CategoryTheory.Limits.Sigma.ι (fun j : Σ d : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor,
        {a : d ⟶ c // S.arrows a} => (sectionPairFunctor g hZ hY).obj j.1)
        ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
    apply epi_of_epi_fac (f := reindex)
      (h := CategoryTheory.Limits.Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
          (sectionPairFunctor g hZ hY).map i.1.2))
    apply CategoryTheory.Limits.Sigma.hom_ext
    intro i
    simp [reindex]
  let η := inverse_image_sheafified_representable (etaleTopology Z.toSchPseudofunctor)
    (etaleTopology Y.toSchPseudofunctor) (sectionPairFunctor g hZ hY) hsieve V
  cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hZ hY).geometric
    (𝟙 _) (η.inv.hom.app (Opposite.op W) q)
    (((toSheafify (etaleTopology Z.toSchPseudofunctor)
      (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V)).hom z)

theorem dmEtaleDiagonalChartSection_structureMap {Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (q : ((sectionPairFunctor g hZ hY).obj V).obj.obj (Opposite.op W))
    (z : globalFunctions V.V.obj) :
    (inducedEtaleRingedToposMorphism g hZ hY).structureMap.hom.app (Opposite.op W)
        (dmEtaleDiagonalChartSection g hZ hY V W q z) =
      (toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (Opposite.op W)
        (globalFunctionsMap q.1.hom z) := by
  letI : CategoryTheory.Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts Z hZ
  letI : CategoryTheory.Limits.HasPullbacks (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Z.toSchPseudofunctor
  letI : CategoryTheory.Limits.PreservesLimitsOfShape (CategoryTheory.Discrete CategoryTheory.Limits.WalkingPair) (sectionPairFunctor g hZ hY) :=
    sectionPairFunctor_preservesBinaryProducts g hZ hY
  letI : CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingCospan (sectionPairFunctor g hZ hY) :=
    sectionPairFunctor_preservesPullbacks g hZ hY
  letI : CategoryTheory.Limits.HasColimitsOfSize.{u + 1, u + 1}
      (Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let hsieve : ∀ (c : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (S : Sieve c),
      S ∈ etaleTopology Z.toSchPseudofunctor c →
      Epi (CategoryTheory.Limits.Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor,
        {a : d ⟶ c // S.arrows a}) => (sectionPairFunctor g hZ hY).map i.2.1) := by
    intro c S hS
    have := sectionPair_coveringSieve_epi g hZ hY c S hS
    let reindex := CategoryTheory.Limits.Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
      CategoryTheory.Limits.Sigma.ι (fun j : Σ d : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor,
        {a : d ⟶ c // S.arrows a} => (sectionPairFunctor g hZ hY).obj j.1)
        ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
    apply epi_of_epi_fac (f := reindex)
      (h := CategoryTheory.Limits.Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
          (sectionPairFunctor g hZ hY).map i.1.2))
    apply CategoryTheory.Limits.Sigma.hom_ext
    intro i
    simp [reindex]
  let η := inverse_image_sheafified_representable (etaleTopology Z.toSchPseudofunctor)
    (etaleTopology Y.toSchPseudofunctor) (sectionPairFunctor g hZ hY) hsieve V
  let p : (((inducedEtaleRingedToposMorphism g hZ hY).geometric.L.obj
      ((presheafToSheaf (etaleTopology Z.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (Opposite.op W)) :=
    η.inv.hom.app (Opposite.op W) q
  let μ := (inducedEtaleRingedToposMorphism g hZ hY).structureMap
  let sz : (structureSheafCommRing Z.toSchPseudofunctor).obj.obj (Opposite.op V) :=
    ((toSheafify (etaleTopology Z.toSchPseudofunctor)
      (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V)).hom z
  have hσ : dmEtaleDiagonalChartSection g hZ hY V W q z =
      cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism g hZ hY).geometric (𝟙 _) p sz := rfl
  have step1 : μ.hom.app (Opposite.op W)
        (dmEtaleDiagonalChartSection g hZ hY V W q z) =
      cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism g hZ hY).geometric μ p sz := by
    have hsq := cotangentPulledBackRingSections_square
      (inducedEtaleRingedToposMorphism g hZ hY).geometric (𝟙 _) μ (𝟙 _) μ (by simp) p
    have h := DFunLike.congr_fun hsq sz
    rw [hσ]
    exact h
  have step2 : cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism g hZ hY).geometric μ p sz =
      (toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (Opposite.op W)
        (globalFunctionsMap q.1.hom z) := by
    have hex := (cotangentPulledBackRingSections_exists
      (inducedEtaleRingedToposMorphism g hZ hY).geometric μ p).choose_spec sz
    have ht : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          (inducedEtaleRingedToposMorphism g hZ hY).geometric).homEquiv _ _ μ =
        structureSheafRingMap g hZ hY :=
      Equiv.apply_symm_apply _ _
    rw [show cotangentPulledBackRingSections
          (inducedEtaleRingedToposMorphism g hZ hY).geometric μ p sz =
        evaluateDirectImageSection
          (F := (sheafCompose (etaleTopology Y.toSchPseudofunctor)
            (forget CommRingCat.{u + 1})).obj
            (structureSheafCommRing Y.toSchPseudofunctor))
          (inducedEtaleRingedToposMorphism g hZ hY).geometric p
          (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            (inducedEtaleRingedToposMorphism g hZ hY).geometric).homEquiv _ _ μ).hom.app
            (Opposite.op V) sz) from hex, ht]
    letI : Epi (CategoryTheory.Limits.Sigma.desc fun c =>
        CategoryTheory.Limits.terminal.from ((sectionPairFunctor g hZ hY).obj c)) :=
      sectionPair_globalCoproductEpi g hZ hY
    have hpart := (f_u_representable_eval (etaleTopology Z.toSchPseudofunctor)
      (etaleTopology Y.toSchPseudofunctor) (sectionPairFunctor g hZ hY) hsieve).2
      ((sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
        (structureSheafCommRing Y.toSchPseudofunctor)) V
      ((structureSheafRingMap g hZ hY).hom.app (Opposite.op V) sz)
    have hβeval : (((structureSheafRingMap g hZ hY).hom.app (Opposite.op V) sz).hom.app
          (Opposite.op W)) q =
        (toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor)).app (Opposite.op W)
          (globalFunctionsMap q.1.hom z) := by
      have hβapp : ∀ (W' : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
          (sp : ((sectionPairFunctor g hZ hY).obj V).obj.obj W'),
          ((structureSheafRingMap g hZ hY).hom.app (Opposite.op V) sz).hom.app W' sp =
            (sectionwiseValue g hZ hY V z).hom.app W' sp := by
        intro W' sp
        simp only [structureSheafRingMap]
        rw [Adjunction.homEquiv_symm_apply]
        exact congrArg (fun φ : (sectionPairFunctor g hZ hY).obj V ⟶
            (sheafCompose (etaleTopology Y.toSchPseudofunctor)
              (forget CommRingCat.{u + 1})).obj
              (structureSheafCommRing Y.toSchPseudofunctor) => (φ.hom.app W') sp)
          (congrArg (fun f : structurePresheaf Z.toSchPseudofunctor ⟶
              ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hZ hY)).obj
                (structureSheafCommRing Y.toSchPseudofunctor)).obj =>
            (f.app (Opposite.op V)).hom z)
            (toSheafify_sheafifyLift (etaleTopology Z.toSchPseudofunctor) _ _))
      exact (hβapp (Opposite.op W) q).trans
        (sectionwiseValue_hom_app_apply g hZ hY V z (Opposite.op W) q)
    simp only [evaluateDirectImageSection]
    have hcomp : (((inducedEtaleRingedToposMorphism g hZ hY).geometric.adj.homEquiv _ _).symm
          (((sheafificationAdjunction (etaleTopology Z.toSchPseudofunctor)
            (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm
              ((structureSheafRingMap g hZ hY).hom.app (Opposite.op V) sz)))).hom.app
          (Opposite.op W) p =
        ((η.inv ≫ ((inducedEtaleRingedToposMorphism g hZ hY).geometric.adj.homEquiv _ _).symm
          (((sheafificationAdjunction (etaleTopology Z.toSchPseudofunctor)
            (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm
              (show ((inducedEtaleRingedToposMorphism g hZ hY).geometric.R.obj
                  ((sheafCompose (etaleTopology Y.toSchPseudofunctor)
                    (forget CommRingCat.{u + 1})).obj
                    (structureSheafCommRing Y.toSchPseudofunctor))).obj.obj
                  (Opposite.op V) from
                (structureSheafRingMap g hZ hY).hom.app (Opposite.op V) sz))))).hom.app
          (Opposite.op W) q := rfl
    exact (congrArg (fun φ => (φ.hom.app (Opposite.op W)) q) hpart).trans hβeval
  exact step1.trans step2

theorem dmEtaleDiagonalChartSection_add {Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (q : ((sectionPairFunctor g hZ hY).obj V).obj.obj (Opposite.op W))
    (z₁ z₂ : globalFunctions V.V.obj) :
    dmEtaleDiagonalChartSection g hZ hY V W q (z₁ + z₂) =
      dmEtaleDiagonalChartSection g hZ hY V W q z₁ +
        dmEtaleDiagonalChartSection g hZ hY V W q z₂ := by
  simp only [dmEtaleDiagonalChartSection]
  rw [show ((toSheafify (etaleTopology Z.toSchPseudofunctor)
        (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V)).hom (z₁ + z₂) =
      ((toSheafify (etaleTopology Z.toSchPseudofunctor)
        (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V)).hom z₁ +
      ((toSheafify (etaleTopology Z.toSchPseudofunctor)
        (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V)).hom z₂ from
    map_add _ _ _]
  exact map_add _ _ _

theorem dmEtaleDiagonalChartSection_mul {Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (q : ((sectionPairFunctor g hZ hY).obj V).obj.obj (Opposite.op W))
    (z₁ z₂ : globalFunctions V.V.obj) :
    dmEtaleDiagonalChartSection g hZ hY V W q (z₁ * z₂) =
      dmEtaleDiagonalChartSection g hZ hY V W q z₁ *
        dmEtaleDiagonalChartSection g hZ hY V W q z₂ := by
  simp only [dmEtaleDiagonalChartSection]
  rw [show ((toSheafify (etaleTopology Z.toSchPseudofunctor)
        (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V)).hom (z₁ * z₂) =
      ((toSheafify (etaleTopology Z.toSchPseudofunctor)
        (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V)).hom z₁ *
      ((toSheafify (etaleTopology Z.toSchPseudofunctor)
        (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V)).hom z₂ from
    map_mul _ _ _]
  exact map_mul _ _ _

theorem dmEtaleDiagonalChartSection_one {Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (q : ((sectionPairFunctor g hZ hY).obj V).obj.obj (Opposite.op W)) :
    dmEtaleDiagonalChartSection g hZ hY V W q 1 = 1 := by
  simp only [dmEtaleDiagonalChartSection]
  simp only [show ((toSheafify (etaleTopology Z.toSchPseudofunctor)
        (structurePresheaf Z.toSchPseudofunctor)).app (Opposite.op V)).hom
        (1 : globalFunctions V.V.obj) = 1 from map_one _]
  exact map_one _

/-- The tensor-product partial derivation: from a derivation `d` of `C` over `R0`, there is a
unique derivation of `R1 ⊗[R0] R2` over `R2` sending `algebraMap R1 (R1 ⊗[R0] R2) x *
algebraMap R2 (R1 ⊗[R0] R2) y` to `algebraMap R2 C y • d (algebraMap R1 C x)`. -/
theorem dmEtaleTensorDerivation_existsUnique {R0 R1 R2 C M : Type*} [CommRing R0]
    [CommRing R1] [CommRing R2] [CommRing C] [AddCommGroup M]
    [Algebra R0 R1] [Algebra R0 R2] [Algebra R1 C] [Algebra R2 C] [Algebra R0 C]
    [Algebra (TensorProduct R0 R1 R2) C]
    [Algebra R1 (TensorProduct R0 R1 R2)] [Algebra R2 (TensorProduct R0 R1 R2)]
    [IsScalarTower R0 R1 C] [IsScalarTower R0 R2 C]
    [IsScalarTower R1 (TensorProduct R0 R1 R2) C] [IsScalarTower R2 (TensorProduct R0 R1 R2) C]
    [IsScalarTower R0 (TensorProduct R0 R1 R2) C]
    [Module C M] [Module R1 M] [Module R2 M] [Module R0 M] [Module (TensorProduct R0 R1 R2) M]
    [IsScalarTower R1 C M] [IsScalarTower R2 C M] [IsScalarTower R0 C M]
    [IsScalarTower R0 R1 M] [IsScalarTower R0 R2 M]
    [IsScalarTower (TensorProduct R0 R1 R2) C M] [IsScalarTower R1 (TensorProduct R0 R1 R2) M]
    [IsScalarTower R2 (TensorProduct R0 R1 R2) M]
    (h₁ : ∀ x : R1, algebraMap R1 (TensorProduct R0 R1 R2) x = TensorProduct.tmul R0 x 1)
    (h₂ : ∀ y : R2, algebraMap R2 (TensorProduct R0 R1 R2) y = TensorProduct.tmul R0 1 y)
    (d : Derivation R0 C M) :
    ∃! D : Derivation R2 (TensorProduct R0 R1 R2) M,
      ∀ x : R1, ∀ y : R2,
        D (algebraMap R1 (TensorProduct R0 R1 R2) x * algebraMap R2 (TensorProduct R0 R1 R2) y) =
          (algebraMap R2 C y) • d (algebraMap R1 C x) := by
  have halg1 : ∀ (r : R0) (x : R1), algebraMap R1 C (r • x) =
      algebraMap R0 C r * algebraMap R1 C x := by
    intro r x
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R0 R1 C]
  have halg2 : ∀ (r : R0) (y : R2), algebraMap R2 C (r • y) =
      algebraMap R0 C r * algebraMap R2 C y := by
    intro r y
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R0 R2 C]
  have hsmulM : ∀ (r : R0) (m : M), algebraMap R0 C r • m = r • m :=
    fun r m => IsScalarTower.algebraMap_smul (R := R0) (A := C) (M := M) r m
  have he1 : ∀ x : R1, algebraMap R1 (TensorProduct R0 R1 R2) x =
      TensorProduct.tmul R0 x 1 := h₁
  have he2 : ∀ y : R2, algebraMap R2 (TensorProduct R0 R1 R2) y =
      TensorProduct.tmul R0 1 y := h₂
  have htmul : ∀ (x : R1) (y : R2),
      algebraMap R1 (TensorProduct R0 R1 R2) x * algebraMap R2 (TensorProduct R0 R1 R2) y =
        TensorProduct.tmul R0 x y := by
    intro x y
    rw [he1, he2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hTC : ∀ (x : R1) (y : R2),
      algebraMap (TensorProduct R0 R1 R2) C (TensorProduct.tmul R0 x y) =
        algebraMap R1 C x * algebraMap R2 C y := by
    intro x y
    have e1 : algebraMap (TensorProduct R0 R1 R2) C
        (algebraMap R1 (TensorProduct R0 R1 R2) x) = algebraMap R1 C x := by
      have hx1 : x • (1 : TensorProduct R0 R1 R2) = TensorProduct.tmul R0 x 1 := by
        rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
        exact congrArg (fun a => TensorProduct.tmul R0 a 1) (mul_one x)
      have h := IsScalarTower.smul_assoc x (1 : TensorProduct R0 R1 R2) (1 : C)
      rw [hx1, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_one, mul_one,
        mul_one, mul_one] at h
      rw [h₁ x]
      exact h
    have e2 : algebraMap (TensorProduct R0 R1 R2) C
        (algebraMap R2 (TensorProduct R0 R1 R2) y) = algebraMap R2 C y := by
      have hy1 : y • (1 : TensorProduct R0 R1 R2) = TensorProduct.tmul R0 1 y := by
        rw [Algebra.smul_def, mul_one, h₂ y]
      have h := IsScalarTower.smul_assoc y (1 : TensorProduct R0 R1 R2) (1 : C)
      rw [hy1, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_one, mul_one,
        mul_one, mul_one] at h
      rw [h₂ y]
      exact h
    rw [← htmul x y, map_mul, e1, e2]
  let Φlin : R1 →ₗ[R0] R2 →ₗ[R0] M :=
    LinearMap.mk₂ R0 (fun x y => (algebraMap R2 C y) • d (algebraMap R1 C x))
      (by intro x₁ x₂ y; simp [map_add, smul_add])
      (by
        intro r x y
        rw [halg1, ← Algebra.smul_def,
          show d (r • algebraMap R1 C x) = r • d (algebraMap R1 C x) from
            map_smul d.toLinearMap r _,
          ← hsmulM r (d (algebraMap R1 C x)),
          ← hsmulM r ((algebraMap R2 C y) • d (algebraMap R1 C x)),
          ← mul_smul, ← mul_smul, mul_comm (algebraMap R0 C r) (algebraMap R2 C y)])
      (by intro x y₁ y₂; simp [map_add, add_smul])
      (by
        intro r x y
        rw [halg2, mul_smul, IsScalarTower.algebraMap_smul])
  let DTlin : (TensorProduct R0 R1 R2) →ₗ[R0] M := TensorProduct.lift Φlin
  have hDTtmul : ∀ (x : R1) (y : R2), DTlin (TensorProduct.tmul R0 x y) =
      (algebraMap R2 C y) • d (algebraMap R1 C x) := by
    intro x y
    exact TensorProduct.lift.tmul x y
  have hDTsmul : ∀ (y : R2) (t : TensorProduct R0 R1 R2), DTlin (y • t) = y • DTlin t := by
    intro y t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => rw [smul_add, map_add, hx, hz, map_add, smul_add]
    | tmul x x' =>
      have h1 : y • (TensorProduct.tmul R0 x x') = TensorProduct.tmul R0 x (y * x') := by
        rw [Algebra.smul_def, he2, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [h1, hDTtmul, hDTtmul, map_mul, mul_smul, IsScalarTower.algebraMap_smul]
  have hmul : ∀ (s t : TensorProduct R0 R1 R2),
      DTlin (s * t) = s • DTlin t + t • DTlin s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => intro t; simp
    | add x z hx hz =>
      intro t
      rw [add_mul, map_add, hx, hz, add_smul, map_add, smul_add]
      abel
    | tmul x₁ y₁ =>
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x z hx hz =>
        rw [mul_add, map_add, hx, hz, map_add, smul_add, add_smul]
        abel
      | tmul x₂ y₂ =>
        have hsmul : ∀ (u : TensorProduct R0 R1 R2) (m : M),
            u • m = (algebraMap (TensorProduct R0 R1 R2) C u) • m :=
          fun u m => (IsScalarTower.algebraMap_smul (R := TensorProduct R0 R1 R2)
            (A := C) (M := M) u m).symm
        rw [Algebra.TensorProduct.tmul_mul_tmul, hDTtmul, hDTtmul, hDTtmul, map_mul,
          map_mul, d.leibniz, hsmul, hsmul, hTC, hTC, smul_add, smul_smul, smul_smul,
          smul_smul, smul_smul]
        congr 1
        · congr 1
          ring
        · congr 1
          ring
  let Dlin : (TensorProduct R0 R1 R2) →ₗ[R2] M :=
    { toFun := DTlin.toFun
      map_add' := DTlin.map_add'
      map_smul' := fun y t => hDTsmul y t }
  refine ⟨⟨Dlin, ?_, ?_⟩, ?_, ?_⟩
  · show Dlin 1 = 0
    change DTlin 1 = 0
    have h1 : (1 : TensorProduct R0 R1 R2) = TensorProduct.tmul R0 (1 : R1) (1 : R2) :=
      Algebra.TensorProduct.one_def
    rw [h1, hDTtmul, map_one, map_one, Derivation.map_one_eq_zero, smul_zero]
  · intro a b
    exact hmul a b
  · intro x y
    rw [htmul x y]
    exact hDTtmul x y
  · intro D' hD'
    apply DFunLike.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => rw [map_add, map_add, hx, hz]
    | tmul x y =>
      have e1 := hD' x y
      rw [htmul x y] at e1
      exact e1.trans (hDTtmul x y).symm

/-- For a morphism `g : Y ⟶ Z` of Deligne-Mumford stacks, suppose every object `U` of the
small etale site of `Y` has a covering presieve whose arrows come from scheme charts `Wc`
admitting a target scheme chart `Vc` with `Vc.U` affine, a section pair `q` over `g` from
`Wc` to `Vc`, and such that the chart-scheme morphism `Wc.U ⟶ Vc.U` induced by `q` is a
closed immersion. Then the structure map of the induced etale ringed-topos morphism of `g`
is locally surjective. No surjectivity hypothesis on `g` is made, and no chart property is
assumed of arbitrary refinements: each generator in the cover carries its own chart data. -/
private theorem diagonalStructureMap_of_closed_charts
    {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (hclosed : ∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      ∃ P : Presieve U,
        Sieve.generate P ∈ etaleTopology Y.toSchPseudofunctor U ∧
        ∀ ⦃W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor⦄ (a : W ⟶ U), P a →
          ∃ (Wc : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
            (Vc : SchemeChartEtaleObjectData Z.toSchPseudofunctor)
            (q : ((sectionPairFunctor g hZ hY).obj Vc.object).obj.obj
              (Opposite.op Wc.object)),
            Wc.object = W ∧ IsAffine Vc.U ∧
              IsClosedImmersion (relativeChartMap g hY hZ Wc Vc q)) :
    Sheaf.IsLocallySurjective (inducedEtaleRingedToposMorphism g hZ hY).structureMap := by
  refine ⟨fun {U} s => ?_⟩
  obtain ⟨P, hPcov, hP⟩ := hclosed U
  refine (etaleTopology Y.toSchPseudofunctor).superset_covering ?_ hPcov
  rw [Sieve.generate_le_iff]
  intro W a haP
  obtain ⟨Wc, Vc, q, rfl, hVaff, hCI⟩ := hP a haP
  -- The structure presheaf of `Y` is a sheaf, so its sheafification can be undone.
  have h1 := (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
    (forget RingCat)).1 (structurePresheaf_isSheaf Y)
  have hSheafY := (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor) (forget CommRingCat)).2 h1
  let sW := ((structureSheafCommRing Y.toSchPseudofunctor).obj.map a.op).hom s
  let wfun : globalFunctions Wc.object.V.obj :=
    (isoSheafify (etaleTopology Y.toSchPseudofunctor) hSheafY).inv.app
      (Opposite.op Wc.object) sW
  have hsW : (toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (Opposite.op Wc.object) wfun = sW := by
    rw [← isoSheafify_hom]
    exact Iso.inv_hom_id_app_apply _ _ sW
  -- Identify the chart algebraic spaces with the represented presheaves of the chart schemes.
  let pW : Wc.object.V.obj ≅ yoneda.obj Wc.U :=
    { hom := Wc.chart.hom.hom
      inv := Wc.chart.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom Wc.chart.hom_inv_id
      inv_hom_id := by
        change Wc.chart.inv.hom ≫ Wc.chart.hom.hom =
          𝟙 (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Wc.U).obj
        exact congrArg InducedCategory.Hom.hom Wc.chart.inv_hom_id }
  let pV : Vc.object.V.obj ≅ yoneda.obj Vc.U :=
    { hom := Vc.chart.hom.hom
      inv := Vc.chart.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom Vc.chart.hom_inv_id
      inv_hom_id := by
        change Vc.chart.inv.hom ≫ Vc.chart.hom.hom =
          𝟙 (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Vc.U).obj
        exact congrArg InducedCategory.Hom.hom Vc.chart.inv_hom_id }
  have hpWinv : pW.inv = Wc.chart.inv.hom := rfl
  have hpVhom : pV.hom = Vc.chart.hom.hom := rfl
  have hpVinv : pV.inv = Vc.chart.inv.hom := rfl
  -- Pullback along the chart map is, after the chart identifications, pullback along `q`.
  have hrep : ∀ srep : globalFunctions (yoneda.obj Vc.U),
      representedGlobalSectionsEvaluation Wc.U
          (globalFunctionsMap (yoneda.map (relativeChartMap g hY hZ Wc Vc q)) srep)
        = (relativeChartMap g hY hZ Wc Vc q).appTop.hom
          (representedGlobalSectionsEvaluation Vc.U srep) := by
    intro srep
    rw [representedGlobalSectionsEvaluation_apply, representedGlobalSectionsEvaluation_apply,
      globalFunctionsMap_apply_val]
    have hc := srep.2 (j := (yoneda.obj Vc.U).elementsMk (Opposite.op Vc.U) (𝟙 Vc.U))
      (j' := (NatTrans.mapElements (yoneda.map (relativeChartMap g hY hZ Wc Vc q))).obj
        ((yoneda.obj Wc.U).elementsMk (Opposite.op Wc.U) (𝟙 Wc.U)))
      { hom := (relativeChartMap g hY hZ Wc Vc q).op, map_val := by simp }
    exact hc.symm
  have hφ : pW.inv ≫ q.1.hom
      = yoneda.map (relativeChartMap g hY hZ Wc Vc q) ≫ pV.inv := by
    calc pW.inv ≫ q.1.hom
        = (pW.inv ≫ q.1.hom ≫ pV.hom) ≫ pV.inv := by simp
      _ = yoneda.map (relativeChartMap g hY hZ Wc Vc q) ≫ pV.inv := by
          rw [relativeChartMap_yonedaMap g hY hZ Wc Vc q, hpWinv, hpVhom]
          rfl
  haveI := hVaff
  haveI := hCI
  obtain ⟨z, hz⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine
    (relativeChartMap g hY hZ Wc Vc q)).2 (globalFunctionsEquivOfIso pW wfun)
  have hz' : (relativeChartMap g hY hZ Wc Vc q).appTop.hom z
      = globalFunctionsEquivOfIso pW wfun := hz
  let zv : globalFunctions Vc.object.V.obj := (globalFunctionsEquivOfIso pV).symm z
  have hzv : globalFunctionsEquivOfIso pV zv = z :=
    RingEquiv.apply_symm_apply _ z
  have hkey : globalFunctionsEquivOfIso pW (globalFunctionsMap q.1.hom zv)
      = (relativeChartMap g hY hZ Wc Vc q).appTop.hom (globalFunctionsEquivOfIso pV zv) := by
    rw [globalFunctionsEquivOfIso_apply, globalFunctionsEquivOfIso_apply,
      globalFunctionsMap_comp_apply]
    have hcomp : globalFunctionsMap (pW.inv ≫ q.1.hom) zv
        = globalFunctionsMap (yoneda.map (relativeChartMap g hY hZ Wc Vc q))
          (globalFunctionsMap pV.inv zv) := by
      rw [globalFunctionsMap_comp_apply, hφ]
    rw [hcomp, hrep]
  have hmap : globalFunctionsMap q.1.hom zv = wfun := by
    apply EquivLike.injective (globalFunctionsEquivOfIso pW)
    rw [hkey, hzv, hz']
  obtain ⟨t, ht⟩ := diagonalStructureMap_sectionPair_lift g hZ hY Vc.object Wc.object q zv
  refine ⟨t, ?_⟩
  rw [ht, hmap, hsW]

attribute [local instance] CategoryTheory.uliftCategory

open scoped Pseudofunctor.StrongTrans in
set_option backward.isDefEq.respectTransparency false in
/-- Transport a section pair along a morphism of target charts: if `ψ : Vc'.V ⟶ Vc.V`
is a morphism of algebraic spaces over `Z0` (that is, `Vc'.v` is the composite of `ψ`
with `Vc.v`), and `φ'` is a morphism `B.V ⟶ Vc'.V` whose composite with `ψ` is the
underlying map of a section pair `qB` for `Vc`, then `φ'` underlies a section pair
for `Vc'`. -/
private theorem sectionPair_of_triangle {Y Z0 : StackInGroupoids.{u}}
    (δ : StackInGroupoids.Hom Y Z0) (hZ : IsDeligneMumford Z0) (hY : IsDeligneMumford Y)
    {B : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    {Vc Vc' : AlgebraicSpaceEtaleObject Z0.toSchPseudofunctor}
    (qB : ((sectionPairFunctor δ hZ hY).obj Vc).obj.obj (Opposite.op B))
    (ψ : Vc'.V ⟶ Vc.V)
    (hV : Vc'.v = CategoryTheory.Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom ψ.hom) Vc.v)
    (φ' : B.V ⟶ Vc'.V) (hφ : φ'.hom ≫ ψ.hom = qB.1.hom) :
    ∃ q' : ((sectionPairFunctor δ hZ hY).obj Vc').obj.obj (Opposite.op B), q'.1 = φ' := by
  refine ⟨⟨φ', ?_⟩, rfl⟩
  rw [hV]
  have hobj : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace B.V).toSchPseudofunctor.obj T),
      ((CategoryTheory.Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ'.hom)
        (CategoryTheory.Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom ψ.hom) Vc.v)).app T).toFunctor.obj x =
      ((CategoryTheory.Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom qB.1.hom) Vc.v).app T).toFunctor.obj x := by
    intro T x
    have hx : ψ.hom.app T.as (φ'.hom.app T.as x.down.as) = qB.1.hom.app T.as x.down.as :=
      congrFun (congrArg (fun α => α.app T.as) hφ) x.down.as
    exact congrArg ((Vc.v.app T).toFunctor.obj) (congrArg ULift.up (congrArg Discrete.mk hx))
  refine CategoryTheory.Pseudofunctor.StrongTrans.isoMk
    (fun T => CategoryTheory.Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => eqToIso (hobj T x) ≪≫ (CategoryTheory.Cat.Hom.toNatIso
        { hom := qB.2.hom.as.app T
          inv := qB.2.inv.as.app T
          hom_inv_id := congrArg (fun m => m.as.app T) qB.2.hom_inv_id
          inv_hom_id := congrArg (fun m => m.as.app T) qB.2.inv_hom_id }).app x)
      (by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨k⟩
        dsimp at k
        subst k
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)))
    (fun {a b} u => by
      apply CategoryTheory.Cat.Hom₂.ext
      ext x
      rcases x with ⟨⟨x⟩⟩
      have hqnat := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
        (qB.2.hom.as.naturality u)
      have vcompNat : ∀ {F G H : CategoryTheory.Pseudofunctor
            (CategoryTheory.LocallyDiscrete Scheme.{u}ᵒᵖ) CategoryTheory.Cat.{u, u + 1}}
          (η : CategoryTheory.Pseudofunctor.StrongTrans F G)
          (θ : CategoryTheory.Pseudofunctor.StrongTrans G H)
          {a b : CategoryTheory.LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (x : F.obj a),
          ((CategoryTheory.Pseudofunctor.StrongTrans.vcomp η θ).naturality f).hom.toNatTrans.app x =
            (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫
              (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) := by
        intro F G H η θ a b f x
        simp only [CategoryTheory.Pseudofunctor.StrongTrans.vcomp,
          CategoryTheory.Pseudofunctor.StrongTrans.mkOfOplax_naturality,
          CategoryTheory.Oplax.StrongTrans.vcomp_naturality_hom]
        erw [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
          CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
          CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.associator_hom_app,
          CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.whiskerLeft_app,
          CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Category.id_comp,
          CategoryTheory.Category.comp_id, CategoryTheory.eqToHom_refl,
          CategoryTheory.Category.id_comp]
        rfl
      have hx : ψ.hom.app a.as (φ'.hom.app a.as x) = qB.1.hom.app a.as x :=
        congrFun (congrArg (fun α => α.app a.as) hφ) x
      have hnatVc := (Vc.v.naturality u).hom.toNatTrans.naturality
        (f := eqToHom (ULift.ext (x := ULift.up (Discrete.mk (ψ.hom.app a.as (φ'.hom.app a.as x)))) (y := ULift.up (Discrete.mk (qB.1.hom.app a.as x))) (Discrete.ext hx)))
      have htoNat : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (y : (ofAlgSpace B.V).toSchPseudofunctor.obj T),
          ((CategoryTheory.Cat.Hom.toNatIso
            { hom := qB.2.hom.as.app T, inv := qB.2.inv.as.app T,
              hom_inv_id := congrArg (fun m => m.as.app T) qB.2.hom_inv_id,
              inv_hom_id := congrArg (fun m => m.as.app T) qB.2.inv_hom_id }).app y).hom =
            (qB.2.hom.as.app T).toNatTrans.app y := fun T y => rfl
      simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
        CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Iso.trans_hom,
        CategoryTheory.eqToIso.hom, CategoryTheory.Cat.Hom.isoMk_hom,
        CategoryTheory.NatTrans.toCatHom₂_toNatTrans,
        NatIso.ofComponents_hom_app, CategoryTheory.Cat.Hom.toNatIso_hom, htoNat, vcompNat,
        CategoryTheory.Pseudofunctor.ofPresheafMap,
        CategoryTheory.Pseudofunctor.ofPresheaf.homMk,
        CategoryTheory.Pseudofunctor.ofPresheaf.isoMk,
        CategoryTheory.eqToHom_map, CategoryTheory.Functor.map_comp,
        CategoryTheory.Category.assoc] at hqnat hnatVc ⊢
      rw [hqnat]
      have hnatφ : ((HodgeAtoms.Stack.ofPresheafHom φ'.hom).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk x)) =
          eqToHom (ULift.ext (x := ULift.up (Discrete.mk (φ'.hom.app b.as (B.V.obj.map u.as x)))) (y := ULift.up (Discrete.mk (Vc'.V.obj.map u.as (φ'.hom.app a.as x)))) (Discrete.ext (φ'.hom.naturality_apply u.as x))) := rfl
      have hnatψ : ((HodgeAtoms.Stack.ofPresheafHom ψ.hom).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk (φ'.hom.app a.as x))) =
          eqToHom (ULift.ext (x := ULift.up (Discrete.mk (ψ.hom.app b.as (Vc'.V.obj.map u.as (φ'.hom.app a.as x))))) (y := ULift.up (Discrete.mk (Vc.V.obj.map u.as (ψ.hom.app a.as (φ'.hom.app a.as x))))) (Discrete.ext (ψ.hom.naturality_apply u.as (φ'.hom.app a.as x)))) :=
        rfl
      have hnatqB : ((HodgeAtoms.Stack.ofPresheafHom qB.1.hom).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk x)) =
          eqToHom (ULift.ext (x := ULift.up (Discrete.mk (qB.1.hom.app b.as (B.V.obj.map u.as x)))) (y := ULift.up (Discrete.mk (Vc.V.obj.map u.as (qB.1.hom.app a.as x)))) (Discrete.ext (qB.1.hom.naturality_apply u.as x))) := rfl
      simp only [hnatφ, hnatqB] at ⊢
      erw [hnatψ, CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map,
        CategoryTheory.eqToHom_map]
      have key : eqToHom (hobj b (((ofAlgSpace B.V).toSchPseudofunctor.map u).toFunctor.obj
            (ULift.up (Discrete.mk x)))) ≫
          eqToHom (congrArg ((Vc.v.app b).toFunctor.obj)
            (ULift.ext (x := ULift.up (Discrete.mk (qB.1.hom.app b.as (B.V.obj.map u.as x)))) (y := ULift.up (Discrete.mk (Vc.V.obj.map u.as (qB.1.hom.app a.as x)))) (Discrete.ext (qB.1.hom.naturality_apply u.as x)))) =
        eqToHom (congrArg
            (((CategoryTheory.Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom ψ.hom) Vc.v).app b).toFunctor.obj)
            (ULift.ext (x := ULift.up (Discrete.mk (φ'.hom.app b.as (B.V.obj.map u.as x)))) (y := ULift.up (Discrete.mk (Vc'.V.obj.map u.as (φ'.hom.app a.as x)))) (Discrete.ext (φ'.hom.naturality_apply u.as x)))) ≫
          eqToHom (congrArg ((Vc.v.app b).toFunctor.obj)
            (ULift.ext (x := ULift.up (Discrete.mk (ψ.hom.app b.as (Vc'.V.obj.map u.as (φ'.hom.app a.as x))))) (y := ULift.up (Discrete.mk (Vc.V.obj.map u.as (ψ.hom.app a.as (φ'.hom.app a.as x))))) (Discrete.ext (ψ.hom.naturality_apply u.as (φ'.hom.app a.as x))))) ≫
          eqToHom (congrArg
            ((((ofAlgSpace Vc.V).toSchPseudofunctor.map u).toFunctor ⋙
              (Vc.v.app b).toFunctor).obj)
            (ULift.ext (x := ULift.up (Discrete.mk (ψ.hom.app a.as (φ'.hom.app a.as x)))) (y := ULift.up (Discrete.mk (qB.1.hom.app a.as x))) (Discrete.ext hx))) := by
        simp only [CategoryTheory.eqToHom_trans]
      have e : (eqToHom (hobj b (((ofAlgSpace B.V).toSchPseudofunctor.map u).toFunctor.obj
              (ULift.up (Discrete.mk x)))) ≫
            eqToHom (congrArg ((Vc.v.app b).toFunctor.obj)
              (ULift.ext (x := ULift.up (Discrete.mk (qB.1.hom.app b.as (B.V.obj.map u.as x)))) (y := ULift.up (Discrete.mk (Vc.V.obj.map u.as (qB.1.hom.app a.as x)))) (Discrete.ext (qB.1.hom.naturality_apply u.as x))))) ≫
          ((Vc.v.naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk (qB.1.hom.app a.as x)))) =
        eqToHom (congrArg
            (((CategoryTheory.Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom ψ.hom) Vc.v).app b).toFunctor.obj)
            (ULift.ext (x := ULift.up (Discrete.mk (φ'.hom.app b.as (B.V.obj.map u.as x)))) (y := ULift.up (Discrete.mk (Vc'.V.obj.map u.as (φ'.hom.app a.as x)))) (Discrete.ext (φ'.hom.naturality_apply u.as x)))) ≫
          eqToHom (congrArg ((Vc.v.app b).toFunctor.obj)
            (ULift.ext (x := ULift.up (Discrete.mk (ψ.hom.app b.as (Vc'.V.obj.map u.as (φ'.hom.app a.as x))))) (y := ULift.up (Discrete.mk (Vc.V.obj.map u.as (ψ.hom.app a.as (φ'.hom.app a.as x))))) (Discrete.ext (ψ.hom.naturality_apply u.as (φ'.hom.app a.as x))))) ≫
          ((Vc.v.naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk (ψ.hom.app a.as (φ'.hom.app a.as x))))) ≫
          eqToHom (congrArg ((Z0.toSchPseudofunctor.map u).toFunctor.obj)
            (hobj a (ULift.up (Discrete.mk x)))) := by
        rw [key]
        simp only [CategoryTheory.Category.assoc]
        exact congrArg (fun f => eqToHom (congrArg
            (((CategoryTheory.Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom ψ.hom) Vc.v).app b).toFunctor.obj)
            (ULift.ext (x := ULift.up (Discrete.mk (φ'.hom.app b.as (B.V.obj.map u.as x)))) (y := ULift.up (Discrete.mk (Vc'.V.obj.map u.as (φ'.hom.app a.as x)))) (Discrete.ext (φ'.hom.naturality_apply u.as x)))) ≫
          eqToHom (congrArg ((Vc.v.app b).toFunctor.obj)
            (ULift.ext (x := ULift.up (Discrete.mk (ψ.hom.app b.as (Vc'.V.obj.map u.as (φ'.hom.app a.as x))))) (y := ULift.up (Discrete.mk (Vc.V.obj.map u.as (ψ.hom.app a.as (φ'.hom.app a.as x))))) (Discrete.ext (ψ.hom.naturality_apply u.as (φ'.hom.app a.as x))))) ≫ f)
          hnatVc
      convert congrArg (· ≫ ((Z0.toSchPseudofunctor.map u).toFunctor.map
          ((qB.2.hom.as.app a).toNatTrans.app (ULift.up (Discrete.mk x))))) e using 1 <;>
        simp only [CategoryTheory.eqToHom_trans, ← CategoryTheory.Category.assoc] <;> exact rfl)

open scoped Pseudofunctor.StrongTrans in
set_option backward.isDefEq.respectTransparency false in
/-- The lift of a section pair to a representing space: for a representing space `R` of
`A.V ×_{Z0} S` (where `S` is the affine scheme of the target chart `Vc` via `e`), the
section pair `qA` over `A` for `Vc` gives pointwise isomorphism data `θ` and a morphism
`lA : A.V.obj ⟶ R.space` whose represented fibre-product points are isomorphic to the
section-pair points. This is `SpaceRep.exists_lift` for `k = 𝟙` and
`s = qA.1.hom ≫ e.hom.hom`, with the isomorphism data built from `qA.2`. -/
private theorem spaceRepLift_of_affine_sectionPair {Y Z0 : StackInGroupoids.{u}}
    (δ : StackInGroupoids.Hom Y Z0) (hZ : IsDeligneMumford Z0) (hY : IsDeligneMumford Y)
    {A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    {Vc : AlgebraicSpaceEtaleObject Z0.toSchPseudofunctor}
    {S : Scheme.{u}}
    (e : Vc.V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S)
    (qA : ((sectionPairFunctor δ hZ hY).obj Vc).obj.obj (Opposite.op A))
    (R : SpaceRep (A.v.vcomp δ)
      (CategoryTheory.Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom e.inv.hom) Vc.v)) :
    ∃ (θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : A.V.obj.obj b),
      ((A.v.vcomp δ).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk z)) ≅
        ((CategoryTheory.Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom e.inv.hom) Vc.v).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))),
    ∃ lA : A.V.obj ⟶ R.space, ∀ (b : Scheme.{u}ᵒᵖ) (z : A.V.obj.obj b),
      Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk (lA.app b z))) ≅
        (⟨ULift.up (Discrete.mk z),
          ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))), θ b z⟩ :
          CategoryTheory.Limits.CategoricalPullback ((A.v.vcomp δ).app ⟨b⟩).toFunctor
            ((CategoryTheory.Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom e.inv.hom) Vc.v).app ⟨b⟩).toFunctor)) := by
  let tS : (schemeStack S).toSchPseudofunctor.StrongTrans Z0.toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom e.inv.hom) Vc.v
  -- The section pair gives the pointwise isomorphism data for the lift to `R`.
  have heq : e.hom.hom ≫ e.inv.hom = 𝟙 Vc.V.obj := by
    have h := congrArg (fun φ : Vc.V ⟶ Vc.V => φ.hom) e.hom_inv_id
    simpa using h
  have hpt : ∀ (b : Scheme.{u}ᵒᵖ) (z : A.V.obj.obj b),
      e.inv.hom.app b (e.hom.hom.app b (qA.1.hom.app b z)) = qA.1.hom.app b z := by
    intro b z
    exact CategoryTheory.ConcreteCategory.congr_hom
      (congrArg (fun α : Vc.V.obj ⟶ Vc.V.obj => α.app b) heq) (qA.1.hom.app b z)
  let θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : A.V.obj.obj b),
      ((A.v.vcomp δ).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk z)) ≅
        (tS.app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z)))) :=
    fun b z =>
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b⟩)).app
        (ULift.up (Discrete.mk z))).symm ≪≫
      eqToIso (congrArg (fun w => (Vc.v.app ⟨b⟩).toFunctor.obj
        (ULift.up (Discrete.mk w))) (hpt b z).symm)
  have hθ : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (z : A.V.obj.obj b),
      (((A.v.vcomp δ).naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk z)) ≫
        (Z0.toSchPseudofunctor.map w.toLoc).toFunctor.map (θ b z).hom ≫
          (tS.naturality w.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))) ≫
        (tS.app ⟨b'⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj S) (X := b')
            (M := ULift.up (Discrete.mk
              ((yoneda.obj S).map w (e.hom.hom.app b (qA.1.hom.app b z)))))
            (N := ULift.up (Discrete.mk
              (e.hom.hom.app b' (qA.1.hom.app b' (A.V.obj.map w z)))))
            (NatTrans.naturality_apply (qA.1.hom ≫ e.hom.hom) w z).symm) =
      ((A.v.vcomp δ).app ⟨b'⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.homMk (P := A.V.obj) (X := b')
            (M := ULift.up (Discrete.mk
              (A.V.obj.map w z)))
            (N := ULift.up (Discrete.mk
              (A.V.obj.map w z)))
            (NatTrans.naturality_apply (𝟙 A.V.obj) w z).symm) ≫
        (θ b' (A.V.obj.map w z)).hom := by
    intro b b' w z
    have hnat := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk z)))
      (qA.2.hom.as.naturality w.toLoc)
    have vcompNat : ∀ {F G H : CategoryTheory.Pseudofunctor
          (CategoryTheory.LocallyDiscrete Scheme.{u}ᵒᵖ) CategoryTheory.Cat.{u, u + 1}}
        (η : CategoryTheory.Pseudofunctor.StrongTrans F G)
        (θ : CategoryTheory.Pseudofunctor.StrongTrans G H)
        {a b : CategoryTheory.LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (x : F.obj a),
        ((CategoryTheory.Pseudofunctor.StrongTrans.vcomp η θ).naturality f).hom.toNatTrans.app x =
          (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫
            (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) := by
      intro F G H η θ a b f x
      simp only [CategoryTheory.Pseudofunctor.StrongTrans.vcomp,
        CategoryTheory.Pseudofunctor.StrongTrans.mkOfOplax_naturality,
        CategoryTheory.Oplax.StrongTrans.vcomp_naturality_hom]
      erw [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
        CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
        CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.associator_hom_app,
        CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.whiskerLeft_app,
        CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Category.id_comp,
        CategoryTheory.Category.comp_id, CategoryTheory.eqToHom_refl,
        CategoryTheory.Category.id_comp]
      rfl
    have vcompNatInv : ∀ {F G H : CategoryTheory.Pseudofunctor
          (CategoryTheory.LocallyDiscrete Scheme.{u}ᵒᵖ) CategoryTheory.Cat.{u, u + 1}}
        (η : CategoryTheory.Pseudofunctor.StrongTrans F G)
        (θ : CategoryTheory.Pseudofunctor.StrongTrans G H)
        {a b : CategoryTheory.LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (x : F.obj a),
        ((CategoryTheory.Pseudofunctor.StrongTrans.vcomp η θ).naturality f).inv.toNatTrans.app x =
          (θ.naturality f).inv.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
            (θ.app b).toFunctor.map ((η.naturality f).inv.toNatTrans.app x) := by
      intro F G H η θ a b f x
      simp only [CategoryTheory.Pseudofunctor.StrongTrans.vcomp,
        CategoryTheory.Pseudofunctor.StrongTrans.mkOfOplax_naturality,
        CategoryTheory.Oplax.StrongTrans.vcomp_naturality_inv]
      erw [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
        CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
        CategoryTheory.Cat.associator_hom_app, CategoryTheory.Cat.associator_inv_app,
        CategoryTheory.Cat.associator_hom_app, CategoryTheory.Cat.whiskerLeft_app,
        CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Category.id_comp,
        CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp]
      erw [CategoryTheory.eqToHom_refl, CategoryTheory.Category.comp_id]
      rfl
    have hθhom : ∀ (bb : Scheme.{u}ᵒᵖ) (zz : A.V.obj.obj bb), (θ bb zz).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨bb⟩)).app
          (ULift.up (Discrete.mk zz))).inv ≫
        eqToHom (congrArg (fun w => (Vc.v.app ⟨bb⟩).toFunctor.obj
          (ULift.up (Discrete.mk w))) (hpt bb zz).symm) := fun bb zz => rfl
    simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
      CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Iso.trans_hom,
      CategoryTheory.Iso.symm_hom, CategoryTheory.eqToIso.hom,
      CategoryTheory.Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      hθhom, vcompNat, vcompNatInv, CategoryTheory.Pseudofunctor.ofPresheafMap,
      CategoryTheory.Pseudofunctor.ofPresheaf.homMk,
      CategoryTheory.Pseudofunctor.ofPresheaf.isoMk,
      CategoryTheory.eqToHom_map, CategoryTheory.Functor.map_comp,
      CategoryTheory.Category.assoc] at hnat ⊢
    have hnateinv : ((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).naturality
          w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z)))) =
        eqToHom (ULift.ext
          (x := ULift.up (Discrete.mk
            (Vc.V.obj.map w (e.inv.hom.app b (e.hom.hom.app b (qA.1.hom.app b z))))))
          (y := ULift.up (Discrete.mk
            (e.inv.hom.app b' (((TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S).obj).map w
              (e.hom.hom.app b (qA.1.hom.app b z))))))
          (Discrete.ext (e.inv.hom.naturality_apply w
            (e.hom.hom.app b (qA.1.hom.app b z))).symm)) := rfl
    have hpt_eq : ULift.up (Discrete.mk (A.V.obj.map w z)) =
        (((ofAlgSpace A.V).toSchPseudofunctor.map w.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk z))) := rfl
    have hstep : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b'⟩)).app
            (ULift.up (Discrete.mk (A.V.obj.map w z)))).hom =
          (qA.2.hom.as.app ⟨b'⟩).toNatTrans.app
            (ULift.up (Discrete.mk (A.V.obj.map w z))) := by
        simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom]
    have hmi : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b'⟩)).app
          (ULift.up (Discrete.mk (A.V.obj.map w z)))).inv ≫
        (qA.2.hom.as.app ⟨b'⟩).toNatTrans.app
          (((ofAlgSpace A.V).toSchPseudofunctor.map w.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk z))) = 𝟙 _ := by
      have h1 := CategoryTheory.Iso.inv_hom_id
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b'⟩)).app
          (ULift.up (Discrete.mk (A.V.obj.map w z))))
      rw [hstep, hpt_eq] at h1
      exact h1
    have hhi : (Z0.toSchPseudofunctor.map w.toLoc).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b⟩)).app
            (ULift.up (Discrete.mk z))).hom ≫
        (Z0.toSchPseudofunctor.map w.toLoc).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b⟩)).app
            (ULift.up (Discrete.mk z))).inv = 𝟙 _ := by
      rw [← CategoryTheory.Functor.mapIso_hom, ← CategoryTheory.Functor.mapIso_inv]
      exact CategoryTheory.Iso.hom_inv_id _
    have h2 := congrArg
      (fun f => ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b'⟩)).app
          (ULift.up (Discrete.mk (A.V.obj.map w z)))).inv ≫ f) hnat
    rw [← CategoryTheory.Category.assoc] at h2
    erw [hmi, CategoryTheory.Category.id_comp] at h2
    simp only [← CategoryTheory.Category.assoc] at ⊢
    rw [h2]
    have hhom_b : (qA.2.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk z)) =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b⟩)).app
          (ULift.up (Discrete.mk z))).hom := by
      simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
    rw [hhom_b]
    simp only [CategoryTheory.Category.assoc, hhi, CategoryTheory.Category.comp_id] at ⊢
    have htSinv : (tS.naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z)))) =
        ((Vc.v).naturality w.toLoc).inv.toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))) ≫
          ((Vc.v).app ⟨b'⟩).toFunctor.map
            (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).naturality
              w.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))) :=
      vcompNatInv (HodgeAtoms.Stack.ofPresheafHom e.inv.hom) Vc.v w.toLoc
        (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))
    erw [htSinv, hnateinv, CategoryTheory.eqToHom_map]
    simp only [CategoryTheory.Category.id_comp] at ⊢
    have hnatVc := (Vc.v.naturality w.toLoc).hom.toNatTrans.naturality
      (f := eqToHom (congrArg (fun w => ULift.up (Discrete.mk w)) (hpt b z).symm))
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map] at hnatVc
    have eseg : ((Vc.v).naturality w.toLoc).hom.toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom qA.1.hom).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk z))) ≫
        eqToHom (id (congrArg (Z0.toSchPseudofunctor.map w.toLoc).toFunctor.obj
          (congrArg (fun w => ((Vc.v).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk w))) (hpt b z).symm))) =
      eqToHom (congrArg ((Vc.v).app ⟨b'⟩).toFunctor.obj
          (congrArg
            (((ofAlgSpace Vc.V).toSchPseudofunctor.map w.toLoc).toFunctor.obj)
            (congrArg (fun w => ULift.up (Discrete.mk w)) (hpt b z).symm))) ≫
        ((Vc.v).naturality w.toLoc).hom.toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))) :=
      hnatVc.symm
    erw [CategoryTheory.Category.id_comp]
    have e2 : (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b'⟩)).app
          (ULift.up (Discrete.mk (A.V.obj.map w z)))).inv ≫
        eqToHom (id (congrArg ((Vc.v).app ⟨b'⟩).toFunctor.obj
          (ULift.ext (x := ULift.up (Discrete.mk (qA.1.hom.app b' (A.V.obj.map w z))))
            (y := ULift.up (Discrete.mk (Vc.V.obj.map w (qA.1.hom.app b z))))
            (Discrete.ext (qA.1.hom.naturality_apply w z))))) ≫
        ((Vc.v).naturality w.toLoc).hom.toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom qA.1.hom).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk z)))) ≫
      eqToHom (id (congrArg (Z0.toSchPseudofunctor.map w.toLoc).toFunctor.obj
        (congrArg (fun w => ((Vc.v).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk w))) (hpt b z).symm))) =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b'⟩)).app
          (ULift.up (Discrete.mk (A.V.obj.map w z)))).inv ≫
        eqToHom (id (congrArg ((Vc.v).app ⟨b'⟩).toFunctor.obj
          (ULift.ext (x := ULift.up (Discrete.mk (qA.1.hom.app b' (A.V.obj.map w z))))
            (y := ULift.up (Discrete.mk (Vc.V.obj.map w (qA.1.hom.app b z))))
            (Discrete.ext (qA.1.hom.naturality_apply w z))))) ≫
        eqToHom (congrArg ((Vc.v).app ⟨b'⟩).toFunctor.obj
          (congrArg
            (((ofAlgSpace Vc.V).toSchPseudofunctor.map w.toLoc).toFunctor.obj)
            (congrArg (fun w => ULift.up (Discrete.mk w)) (hpt b z).symm)))) ≫
        ((Vc.v).naturality w.toLoc).hom.toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))) := by
      simp only [← CategoryTheory.Category.assoc, eseg, CategoryTheory.Category.assoc]
    simp only [← CategoryTheory.Category.assoc] at ⊢
    have hEk : ∀ {X : Z0.toSchPseudofunctor.obj ⟨b'⟩} (h : X = X), eqToHom h = 𝟙 X :=
      fun h => rfl
    simp only [CategoryTheory.Category.assoc] at ⊢
    trans (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b'⟩)).app
          (ULift.up (Discrete.mk (A.V.obj.map w z)))).inv ≫
        eqToHom (congrArg ((Vc.v).app ⟨b'⟩).toFunctor.obj
          (ULift.ext (x := ULift.up (Discrete.mk (qA.1.hom.app b' (A.V.obj.map w z))))
            (y := ULift.up (Discrete.mk (Vc.V.obj.map w (qA.1.hom.app b z))))
            (Discrete.ext (qA.1.hom.naturality_apply w z)))) ≫
        eqToHom (congrArg ((Vc.v).app ⟨b'⟩).toFunctor.obj
          (congrArg (((ofAlgSpace Vc.V).toSchPseudofunctor.map w.toLoc).toFunctor.obj)
            (congrArg (fun w => ULift.up (Discrete.mk w)) (hpt b z).symm))) ≫
        ((Vc.v).naturality w.toLoc).hom.toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))) ≫
        ((Vc.v).naturality w.toLoc).inv.toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))) ≫
        ((Vc.v).app ⟨b'⟩).toFunctor.map
          (eqToHom (ULift.ext
            (x := ULift.up (Discrete.mk
              (Vc.V.obj.map w (e.inv.hom.app b (e.hom.hom.app b (qA.1.hom.app b z))))))
            (y := ULift.up (Discrete.mk
              (e.inv.hom.app b' (((TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S).obj).map w
                (e.hom.hom.app b (qA.1.hom.app b z))))))
            (Discrete.ext (e.inv.hom.naturality_apply w
              (e.hom.hom.app b (qA.1.hom.app b z))).symm))) ≫
        eqToHom (congrArg (tS.app ⟨b'⟩).toFunctor.obj
          (ULift.ext (x := ULift.up (Discrete.mk ((yoneda.obj S).map w (e.hom.hom.app b (qA.1.hom.app b z)))))
            (y := ULift.up (Discrete.mk (e.hom.hom.app b' (qA.1.hom.app b' (A.V.obj.map w z)))))
            (Discrete.ext (NatTrans.naturality_apply (qA.1.hom ≫ e.hom.hom) w z).symm))))
    · simpa only [CategoryTheory.Category.assoc] using
        congrArg (fun k => (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp qA.2 ⟨b'⟩)).app
            (ULift.up (Discrete.mk (A.V.obj.map w z)))).inv ≫
          eqToHom (congrArg ((Vc.v).app ⟨b'⟩).toFunctor.obj
            (ULift.ext (x := ULift.up (Discrete.mk (qA.1.hom.app b' (A.V.obj.map w z))))
              (y := ULift.up (Discrete.mk (Vc.V.obj.map w (qA.1.hom.app b z))))
              (Discrete.ext (qA.1.hom.naturality_apply w z))))) ≫ k ≫
          ((Vc.v).naturality w.toLoc).inv.toNatTrans.app
            (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨b⟩).toFunctor.obj
              (ULift.up (Discrete.mk (e.hom.hom.app b (qA.1.hom.app b z))))) ≫
          ((Vc.v).app ⟨b'⟩).toFunctor.map
            (eqToHom (ULift.ext
              (x := ULift.up (Discrete.mk
                (Vc.V.obj.map w (e.inv.hom.app b (e.hom.hom.app b (qA.1.hom.app b z))))))
              (y := ULift.up (Discrete.mk
                (e.inv.hom.app b' (((TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S).obj).map w
                  (e.hom.hom.app b (qA.1.hom.app b z))))))
              (Discrete.ext (e.inv.hom.naturality_apply w
                (e.hom.hom.app b (qA.1.hom.app b z))).symm))) ≫
          eqToHom (congrArg (tS.app ⟨b'⟩).toFunctor.obj
            (ULift.ext (x := ULift.up (Discrete.mk ((yoneda.obj S).map w (e.hom.hom.app b (qA.1.hom.app b z)))))
              (y := ULift.up (Discrete.mk (e.hom.hom.app b' (qA.1.hom.app b' (A.V.obj.map w z)))))
              (Discrete.ext (NatTrans.naturality_apply (qA.1.hom ≫ e.hom.hom) w z).symm)))) eseg
    · simp at ⊢
      rw [CategoryTheory.cancel_epi]
      simp only [CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_trans] at ⊢
    exact congrArg (fun w => ULift.up (Discrete.mk w)) (qA.1.hom.naturality_apply w z)
  obtain ⟨lA, hlA⟩ := R.exists_lift (𝟙 A.V.obj) (qA.1.hom ≫ e.hom.hom) θ hθ
  exact ⟨θ, lA, hlA⟩

/-- For presheaves on schemes `A, R` with maps `l : A ⟶ R` and `r : R ⟶ A` satisfying
`l ≫ r = 𝟙 A`, an etale atlas `a` of `A` and an etale atlas `b` of `R`, there is a scheme
`P` with a TauCeti-unramified map `p` to the atlas scheme of `b` and an etale surjective
map `q` to the atlas scheme of `a`, compatible over `b` and `a ≫ l`. -/
private theorem unramifiedAtlas_of_section
    {A R : TauCeti.AlgebraicGeometry.SchemePresheaf.{u}}
    {l : A ⟶ R} {r : R ⟶ A} (hsec : l ≫ r = 𝟙 A)
    {Ta T0 : Scheme.{u}} {a : yoneda.obj Ta ⟶ A} {b : yoneda.obj T0 ⟶ R}
    (ha : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas a)
    (hb : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas b) :
    ∃ P : Scheme.{u}, ∃ p : P ⟶ T0, ∃ q : P ⟶ Ta,
      TauCeti.AlgebraicGeometry.Unramified p ∧ Etale q ∧ Surjective q ∧
        yoneda.map p ≫ b = yoneda.map q ≫ a ≫ l := by
  let hbRR := hb.relativelyRepresentable
  let haRR := ha.relativelyRepresentable
  have hqE : Etale (hbRR.snd (a ≫ l)) := hb.etale_snd _
  have hqS : Surjective (hbRR.snd (a ≫ l)) := hb.surjective_snd _
  have hdE : Etale (haRR.snd (b ≫ r)) := ha.etale_snd _
  have hp_eq : yoneda.map (hbRR.fst' (a ≫ l)) ≫ b
      = yoneda.map (hbRR.snd (a ≫ l)) ≫ a ≫ l := by
    calc yoneda.map (hbRR.fst' (a ≫ l)) ≫ b
        = hbRR.fst (a ≫ l) ≫ b := by rw [hbRR.map_fst']
      _ = yoneda.map (hbRR.snd (a ≫ l)) ≫ (a ≫ l) := hbRR.w _
      _ = yoneda.map (hbRR.snd (a ≫ l)) ≫ a ≫ l := (Category.assoc _ _ _).symm
  have hi : yoneda.map (hbRR.snd (a ≫ l)) ≫ a
      = yoneda.map (hbRR.fst' (a ≫ l)) ≫ (b ≫ r) := by
    calc yoneda.map (hbRR.snd (a ≫ l)) ≫ a
        = (yoneda.map (hbRR.snd (a ≫ l)) ≫ a ≫ l) ≫ r := by
          simp only [Category.assoc, hsec, Category.comp_id]
      _ = (yoneda.map (hbRR.fst' (a ≫ l)) ≫ b) ≫ r := by rw [hp_eq]
      _ = yoneda.map (hbRR.fst' (a ≫ l)) ≫ (b ≫ r) := Category.assoc _ _ _
  let w : hbRR.pullback (a ≫ l) ⟶ haRR.pullback (b ≫ r) :=
    haRR.lift' (hbRR.snd (a ≫ l)) (hbRR.fst' (a ≫ l)) hi
  have hw_fst : w ≫ haRR.fst' (b ≫ r) = hbRR.snd (a ≫ l) :=
    haRR.lift'_fst _ _ _
  have hw_snd : w ≫ haRR.snd (b ≫ r) = hbRR.fst' (a ≫ l) :=
    haRR.lift'_snd _ _ _
  haveI : Etale (hbRR.snd (a ≫ l)) := hqE
  haveI : Etale (haRR.snd (b ≫ r)) := hdE
  haveI : TauCeti.AlgebraicGeometry.Unramified (w ≫ haRR.fst' (b ≫ r)) := by
    rw [hw_fst]
    infer_instance
  haveI : TauCeti.AlgebraicGeometry.Unramified w :=
    TauCeti.AlgebraicGeometry.Unramified.of_comp w (haRR.fst' (b ≫ r))
  have hpU : TauCeti.AlgebraicGeometry.Unramified (hbRR.fst' (a ≫ l)) := by
    rw [← hw_snd]
    infer_instance
  exact ⟨hbRR.pullback (a ≫ l), hbRR.fst' (a ≫ l), hbRR.snd (a ≫ l), hpU, hqE, hqS, hp_eq⟩

open scoped Pseudofunctor.StrongTrans in
set_option backward.isDefEq.respectTransparency false in
/-- For a section pair `qA` over a source chart `A` for an affine target chart `(S, e)`,
and given that every base change of `δ` to a scheme has a representing algebraic space
with separated projection admitting an unramified étale presentation, there are a scheme
`P`, an étale atlas `v` of `A.V` from the functor of points of `P`, and an unramified
morphism `u : P ⟶ S` whose functor-of-points map is `v` followed by `qA` and then `e`. -/
private theorem affineSectionPair_unramifiedAtlas {Y Z0 : StackInGroupoids.{u}}
    (δ : StackInGroupoids.Hom Y Z0) (hZ : IsDeligneMumford Z0) (hY : IsDeligneMumford Y)
    (hδ : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z0.toSchPseudofunctor),
      ∃ R : SpaceRep δ t, IsSeparatedHom R.toBase ∧ HoldsViaSome @TauCeti.AlgebraicGeometry.Unramified R.toBase)
    {A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    {Vc : AlgebraicSpaceEtaleObject Z0.toSchPseudofunctor}
    {S : Scheme.{u}} (hS : IsAffine S)
    (e : Vc.V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S)
    (qA : ((sectionPairFunctor δ hZ hY).obj Vc).obj.obj (Opposite.op A)) :
    ∃ (P : Scheme.{u}) (v : yoneda.obj P ⟶ A.V.obj) (u : P ⟶ S),
      TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas v ∧
        TauCeti.AlgebraicGeometry.Unramified u ∧
        yoneda.map u = v ≫ qA.1.hom ≫ e.hom.hom := by
  classical
  haveI : IsAffine S := hS
  -- The target chart over `Z0` attached to the affine scheme `S` via `e`.
  let tS : (schemeStack S).toSchPseudofunctor.StrongTrans Z0.toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom e.inv.hom) Vc.v
  have hIdEtale : HoldsViaSome @Etale (𝟙 (yoneda.obj S)) := by
    refine ⟨⟨S, 𝟙 (yoneda.obj S), TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩
    have hpre : yoneda.preimage ((𝟙 (yoneda.obj S)) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S :=
      yoneda.map_injective (by simp)
    rw [hpre]
    infer_instance
  have htS_etale : IsRepresentableWith (HoldsViaSome @Etale) tS := by
    have hIso : IsIso (e.inv.hom : yoneda.obj S ⟶ Vc.V.obj) := ⟨e.hom.hom, by
      have h := congrArg
        (fun φ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S ⟶
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S => φ.hom) e.inv_hom_id
      simpa using h, by
      have h := congrArg (fun φ : Vc.V ⟶ Vc.V => φ.hom) e.hom_inv_id
      simpa using h⟩
    have hiso : IsEtaleSpaceHom
        (ObjectProperty.homMk (𝟙 (yoneda.obj S) ≫ e.inv.hom) :
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S ⟶ Vc.V) :=
      isEtaleSpaceHom_comp_etaleAtlas
        (S := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S)
        (C := Vc.V) (T := S) (𝟙 (yoneda.obj S)) hIdEtale e.inv.hom
        (@TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _ _
          (e.inv.hom : yoneda.obj S ⟶ Vc.V.obj) hIso)
    have hEq : (ObjectProperty.homMk (𝟙 (yoneda.obj S) ≫ e.inv.hom) :
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S ⟶ Vc.V) = e.inv := by
      apply ObjectProperty.hom_ext
      exact CategoryTheory.Category.id_comp _
    rw [hEq] at hiso
    have hf := (isEtaleSpaceHom_iff _).mp hiso
    refine compositionRepresentableEtale _ Vc.v ?_ Vc.isEtale
    exact hf
  -- Base-change `δ` along `A.v` and then to `S`: a representing space `R` over `S`
  -- admitting an unramified étale presentation.
  have hδunram : IsRepresentableWith
      (HoldsViaSome @TauCeti.AlgebraicGeometry.Unramified) δ := by
    refine ⟨Y.isGroupoid, Z0.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, -, hun⟩ := hδ T t
    exact ⟨R, hun⟩
  have hcomp : IsRepresentableWith (HoldsViaSome @TauCeti.AlgebraicGeometry.Unramified)
      (A.v.vcomp δ) := by
    refine compositionRepresentable_of_comp (P₁ := @Etale)
      (P₂ := @TauCeti.AlgebraicGeometry.Unramified)
      (P₃ := @TauCeti.AlgebraicGeometry.Unramified) ?_ A.v δ A.isEtale hδunram
    intro X Y' Z' k l hk hl
    haveI : Etale k := hk
    exact MorphismProperty.comp_mem _ _ _ inferInstance hl
  obtain ⟨R, hR⟩ := ((isRepresentableWith_iff (A.v.vcomp δ)).mp hcomp).2.2 S tS
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  let T0 : Scheme.{u} := π.U
  let t0 : T0 ⟶ S := yoneda.preimage (π.a ≫ R.toBase)
  have ht0_map : yoneda.map t0 = π.a ≫ R.toBase := yoneda.map_preimage _
  haveI : TauCeti.AlgebraicGeometry.Unramified t0 := hπ
  -- The first projection of `R` to the chart space `A.V`.
  let fstR : R.space ⟶ A.V.obj :=
    { app := fun b => TypeCat.ofHom fun x =>
        Pseudofunctor.ofPresheaf.objEquiv b
          ((R.equiv b).obj (ULift.up (Discrete.mk x))).fst
      naturality := fun {b b'} u => by
        ext x
        exact (Pseudofunctor.ofPresheaf.eq_of_hom
          ((R.naturality u).hom.app (ULift.up (Discrete.mk x))).fst).trans
          (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj u.toLoc _) }
  have fstR_app : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      fstR.app b x = Pseudofunctor.ofPresheaf.objEquiv b
        ((R.equiv b).obj (ULift.up (Discrete.mk x))).fst := fun b x => rfl
  -- An étale atlas of the chart space `A.V`.
  obtain ⟨Ta, aA, haA⟩ := A.V.property.exists_etaleAtlas
  obtain ⟨θ, lA, hlA⟩ := spaceRepLift_of_affine_sectionPair δ hZ hY e qA R
  have hsec : lA ≫ fstR = 𝟙 A.V.obj := by
    ext b z
    show fstR.app b (lA.app b z) = z
    rw [fstR_app]
    exact CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom (hlA b z).some.hom.fst
  have hbase : lA ≫ R.toBase = qA.1.hom ≫ e.hom.hom := by
    ext b z
    show R.toBase.app b (lA.app b z) = e.hom.hom.app b (qA.1.hom.app b z)
    rw [SpaceRep.toBase_app]
    exact CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom (hlA b z).some.hom.snd
  obtain ⟨P, p, q, hpU, hqE, hqS, hp_eq⟩ :=
    unramifiedAtlas_of_section hsec haA π.isEtaleAtlas
  refine ⟨P, yoneda.map q ≫ aA, p ≫ t0, ?_, ?_, ?_⟩
  · haveI : Etale q := hqE
    haveI : Surjective q := hqS
    exact haA.yoneda_map_comp q
  · haveI : TauCeti.AlgebraicGeometry.Unramified p := hpU
    infer_instance
  · calc yoneda.map (p ≫ t0)
        = yoneda.map p ≫ yoneda.map t0 := yoneda.map_comp p t0
      _ = yoneda.map p ≫ (π.a ≫ R.toBase) := by rw [ht0_map]
      _ = (yoneda.map p ≫ π.a) ≫ R.toBase := (Category.assoc _ _ _).symm
      _ = (yoneda.map q ≫ aA ≫ lA) ≫ R.toBase := by rw [hp_eq]
      _ = (yoneda.map q ≫ aA) ≫ (lA ≫ R.toBase) := by simp only [Category.assoc]
      _ = (yoneda.map q ≫ aA) ≫ qA.1.hom ≫ e.hom.hom := by
          rw [hbase, Category.assoc]

/-- For an affine scheme `S`, a scheme `P`, an unramified morphism `u : P ⟶ S`
(Tau Ceti unramified), and a point `x` of `P`, there is an open neighbourhood
`ι : W ⟶ P` of `x`, an affine scheme `E`, a closed immersion `j : W ⟶ E`, and an etale
morphism `t : E ⟶ S` with `j ≫ t = ι ≫ u`. -/
private theorem affineSectionPair_pointFactorization {P S : Scheme.{u}} (hS : IsAffine S)
    {u : P ⟶ S} (hu : TauCeti.AlgebraicGeometry.Unramified u) (x : P) :
    ∃ (W : Scheme.{u}) (ι : W ⟶ P) (w : W), IsOpenImmersion ι ∧ ι w = x ∧
      ∃ (E : Scheme.{u}), IsAffine E ∧ ∃ (j : W ⟶ E) (t : E ⟶ S),
        IsClosedImmersion j ∧ Etale t ∧ j ≫ t = ι ≫ u := by
  haveI : IsAffine S := hS
  haveI : TauCeti.AlgebraicGeometry.Unramified u := hu
  obtain ⟨E, hECommRing, hEAlg, hEEtale, W, ι, j, w, hι, hj, hcomm, hx⟩ :=
    (u ≫ S.isoSpec.hom).exists_isClosedImmersion_etale_of_unramified x
  letI : CommRing E := hECommRing
  letI : Algebra (Γ(S, ⊤)) E := hEAlg
  letI : Algebra.Etale (Γ(S, ⊤)) E := hEEtale
  have htSpec : Etale (Spec.algebraMap (Γ(S, ⊤)) E) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr hEEtale)
  let t : Spec (CommRingCat.of E) ⟶ S :=
    Spec.algebraMap (Γ(S, ⊤)) E ≫ S.isoSpec.inv
  have ht : Etale t := by
    haveI : Etale (Spec.algebraMap (Γ(S, ⊤)) E) := htSpec
    show Etale (Spec.algebraMap (Γ(S, ⊤)) E ≫ S.isoSpec.inv)
    infer_instance
  have heq : j ≫ t = ι ≫ u := by
    calc j ≫ t = (j ≫ Spec.algebraMap (Γ(S, ⊤)) E) ≫ S.isoSpec.inv :=
          (Category.assoc _ _ _).symm
      _ = (ι ≫ (u ≫ S.isoSpec.hom)) ≫ S.isoSpec.inv := by rw [hcomm]
      _ = ι ≫ u := by simp [Category.assoc]
  exact ⟨W, ι, w, hι, hx, Spec (CommRingCat.of E), inferInstance, j, t, hj, ht, heq⟩

open scoped Pseudofunctor.StrongTrans in
set_option backward.isDefEq.respectTransparency false in
/-- At a point `x` of the scheme `P` of an etale atlas `v` of the source chart `A`
coming from `affineSectionPair_unramifiedAtlas` (with unramified `u : P ⟶ S` and
`yoneda.map u = v ≫ qA.1.hom ≫ e.hom.hom`), there are scheme charts `Wc` of `Y` and
`Vc'` of `Z0`, a section pair `q` from `Wc` to `Vc'`, an arrow `b : Wc.object ⟶ A`
of the small etale site, and a point `w` of the chart scheme `Wc.U`, such that
`Vc'.U` is affine, the chart-scheme morphism induced by `q` is a closed immersion,
and `w` maps under the chart isomorphism and `b` to the image of `x` in `A.V`
under `v`. -/
private theorem affineSectionPair_closedChartAt {Y Z0 : StackInGroupoids.{u}}
    (δ : StackInGroupoids.Hom Y Z0) (hZ : IsDeligneMumford Z0) (hY : IsDeligneMumford Y)
    {A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    {Vc : AlgebraicSpaceEtaleObject Z0.toSchPseudofunctor}
    {S : Scheme.{u}} (hS : IsAffine S)
    (e : Vc.V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S)
    (qA : ((sectionPairFunctor δ hZ hY).obj Vc).obj.obj (Opposite.op A))
    {P : Scheme.{u}} {v : yoneda.obj P ⟶ A.V.obj} {u : P ⟶ S}
    (hv : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas v)
    (hu : TauCeti.AlgebraicGeometry.Unramified u)
    (heq : yoneda.map u = v ≫ qA.1.hom ≫ e.hom.hom)
    (x : P) :
    ∃ (Wc : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
      (Vc' : SchemeChartEtaleObjectData Z0.toSchPseudofunctor)
      (q : ((sectionPairFunctor δ hZ hY).obj Vc'.object).obj.obj (Opposite.op Wc.object))
      (b : Wc.object ⟶ A) (w : Wc.U),
      IsAffine Vc'.U ∧ IsClosedImmersion (relativeChartMap δ hY hZ Wc Vc' q) ∧
        Points.map (Wc.chart.inv.hom ≫ (EtaleSiteHom.φ b).hom) (schemePoint Wc.U w) =
          Points.map v (schemePoint P x) := by
  obtain ⟨Ws, ι, w0, hι, hιw, E, hEaff, j, t, hj, ht, hjt⟩ :=
    affineSectionPair_pointFactorization hS hu x
  haveI : IsAffine E := hEaff
  haveI : IsOpenImmersion ι := hι
  haveI : IsClosedImmersion j := hj
  haveI : Etale t := ht
  have hIsoInv : IsIso (e.inv.hom : yoneda.obj S ⟶ Vc.V.obj) := ⟨e.hom.hom, by
    have h := congrArg
      (fun φ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S ⟶
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S => φ.hom) e.inv_hom_id
    simpa using h, by
    have h := congrArg (fun φ : Vc.V ⟶ Vc.V => φ.hom) e.hom_inv_id
    simpa using h⟩
  have hehid : e.hom.hom ≫ e.inv.hom = 𝟙 Vc.V.obj := by
    have h := congrArg (fun φ : Vc.V ⟶ Vc.V => φ.hom) e.hom_inv_id
    simpa using h
  let src : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Ws ⟶ A.V :=
    ObjectProperty.homMk (yoneda.map ι ≫ v)
  have hsrcEt : IsEtaleSpaceHom src := by
    refine isEtaleSpaceHom_comp_etaleAtlas
      (S := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Ws)
      (C := A.V) (T := P) (yoneda.map ι) ?_ v hv
    refine ⟨⟨Ws, 𝟙 (yoneda.obj Ws), TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩
    have hpre : yoneda.preimage ((𝟙 (yoneda.obj Ws)) ≫ yoneda.map ι) = ι :=
      yoneda.map_injective (by simp)
    rw [hpre]
    infer_instance
  let tgt : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj E ⟶ Vc.V :=
    ObjectProperty.homMk (yoneda.map t ≫ e.inv.hom)
  have htgtEt : IsEtaleSpaceHom tgt := by
    refine isEtaleSpaceHom_comp_etaleAtlas
      (S := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj E)
      (C := Vc.V) (T := S) (yoneda.map t) ?_ e.inv.hom
      (@TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _ _ _ hIsoInv)
    refine ⟨⟨E, 𝟙 (yoneda.obj E), TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩
    have hpre : yoneda.preimage ((𝟙 (yoneda.obj E)) ≫ yoneda.map t) = t :=
      yoneda.map_injective (by simp)
    rw [hpre]
    infer_instance
  let Aobj : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Ws
      v := (HodgeAtoms.Stack.ofPresheafHom src.hom).vcomp A.v
      isEtale := compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff src).mp hsrcEt) A.isEtale }
  let VcObj : AlgebraicSpaceEtaleObject Z0.toSchPseudofunctor :=
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj E
      v := (HodgeAtoms.Stack.ofPresheafHom tgt.hom).vcomp Vc.v
      isEtale := compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff tgt).mp htgtEt) Vc.isEtale }
  let Wc : SchemeChartEtaleObjectData Y.toSchPseudofunctor := ⟨Aobj, Ws, Iso.refl _⟩
  let Vc' : SchemeChartEtaleObjectData Z0.toSchPseudofunctor := ⟨VcObj, E, Iso.refl _⟩
  let b : Wc.object ⟶ A := ⟨src, Iso.refl _⟩
  let qB := (((sectionPairFunctor δ hZ hY).obj Vc).obj).map b.op qA
  have hqB : qB.1.hom = src.hom ≫ qA.1.hom := rfl
  let φ' : Aobj.V ⟶ VcObj.V :=
    ObjectProperty.homMk (yoneda.map j)
  have hφ : φ'.hom ≫ tgt.hom = qB.1.hom := by
    rw [hqB]
    show yoneda.map j ≫ (yoneda.map t ≫ e.inv.hom) =
      (yoneda.map ι ≫ v) ≫ qA.1.hom
    calc yoneda.map j ≫ (yoneda.map t ≫ e.inv.hom)
        = (yoneda.map ι ≫ yoneda.map u) ≫ e.inv.hom := by
          rw [← Category.assoc (yoneda.map j) (yoneda.map t) e.inv.hom,
            ← yoneda.map_comp j t, hjt, yoneda.map_comp ι u]
      _ = (yoneda.map ι ≫ (v ≫ qA.1.hom ≫ e.hom.hom)) ≫ e.inv.hom := by rw [heq]
      _ = yoneda.map ι ≫ v ≫ qA.1.hom ≫ (e.hom.hom ≫ e.inv.hom) := by
          simp only [Category.assoc]
      _ = (yoneda.map ι ≫ v) ≫ qA.1.hom := by rw [hehid]; simp
  obtain ⟨q, hq⟩ := sectionPair_of_triangle δ hZ hY qB tgt rfl φ' hφ
  have hrel : relativeChartMap δ hY hZ Wc Vc' q = j := by
    apply yoneda.map_injective
    rw [relativeChartMap_yonedaMap δ hY hZ Wc Vc' q, hq]
    rw [show Wc.chart.inv.hom = 𝟙 _ from rfl, show Vc'.chart.hom.hom = 𝟙 _ from rfl,
      show φ'.hom = yoneda.map j from rfl]
    simp
  have hpt : Points.map (Wc.chart.inv.hom ≫ (EtaleSiteHom.φ b).hom)
        (schemePoint Wc.U w0) = Points.map v (schemePoint P x) := by
    have hbφ : (EtaleSiteHom.φ b).hom = yoneda.map ι ≫ v := rfl
    have step1 : Points.map Wc.chart.inv.hom (schemePoint Wc.U w0) =
        schemePoint Ws w0 := pointsMap_id _ _
    rw [pointsMap_comp, step1, hbφ, pointsMap_comp, schemePoint_map, hιw]
  exact ⟨Wc, Vc', q, b, w0, hEaff, hrel ▸ hj, hpt⟩

/-- If `q : W → V` has separated unramified relative diagonal `δ : W → W ×_V W`, and `W`
and `W ×_V W` are Deligne–Mumford, then the inverse-image structure map on their small étale
ringed topoi is locally surjective. The passage is by affine scheme etale charts
(`etale_slice_ringed_topos_equivalence` and `dm_affine_etale_covers_top`); on schemes, an
unramified morphism is etale-locally a closed immersion (Stacks Project, Tag 04HH). -/
@[blueprint "dm_etale_diagonal_structure_map_locally_surjective"]
theorem dmEtaleDiagonalStructureMap_isLocallySurjective
    {W V : StackInGroupoids.{u}} (hW : IsDeligneMumford W)
    (q : StackInGroupoids.Hom W V) (_hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (StackInGroupoids.twoFiberProduct q q)) :
    let δ : StackInGroupoids.Hom W (StackInGroupoids.twoFiberProduct q q) :=
      relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q
    Sheaf.IsLocallySurjective (inducedEtaleRingedToposMorphism δ hD hW).structureMap := by
  intro δ
  have hδrep := ((hasSeparatedUnramifiedDiagonal_iff q).mp _hq).2.2
  refine diagonalStructureMap_of_closed_charts δ hD hW (fun U => ?_)
  obtain ⟨I, Vc, hVcTop, hVcAff⟩ :=
    dmAffineEtale_coversTop (StackInGroupoids.twoFiberProduct q q) hD
  have hVcTop' : (etaleTopology (StackInGroupoids.twoFiberProduct q q).toSchPseudofunctor).CoversTop
      (fun i' : ULift.{u + 2} I => Vc i'.down) := by
    intro X
    have hX := hVcTop X
    refine (etaleTopology _).superset_covering ?_ hX
    intro Z f hf
    obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff Vc f).mp hf
    exact (Sieve.mem_ofObjects_iff _ f).mpr ⟨ULift.up i, ⟨g⟩⟩
  obtain ⟨Sσ, hSσ, hsec⟩ := sectionPairCoverRefinementOfCover
    δ hD hW
    (ULift.{u + 2} I) (fun i' => Vc i'.down) hVcTop' U
  let R : Presieve U := fun {B} _ =>
    ∃ (Wc : SchemeChartEtaleObjectData W.toSchPseudofunctor)
      (Vc' : SchemeChartEtaleObjectData (StackInGroupoids.twoFiberProduct q q).toSchPseudofunctor)
      (qq : ((sectionPairFunctor δ hD hW).obj Vc'.object).obj.obj (Opposite.op Wc.object)),
      Wc.object = B ∧ IsAffine Vc'.U ∧
        IsClosedImmersion (relativeChartMap δ hW hD Wc Vc' qq)
  refine ⟨R, ?_, fun _ _ h => h⟩
  have hR : R ∈ etalePrecoverage W.toSchPseudofunctor U := by
    refine (etalePrecoverage_mem_iff R).mpr
      ⟨fun _ f _ => etaleSiteHom_isEtale W hW f, fun x => ?_⟩
    obtain ⟨A, a, ha, y, hy⟩ := etaleTopology_pointSurj_of_mem W hW hSσ x
    obtain ⟨i, ⟨qA⟩⟩ := hsec a ha
    obtain ⟨S, hS, ⟨e⟩⟩ := hVcAff i.down
    obtain ⟨P, v, u₀, hv, hu, heq⟩ :=
      affineSectionPair_unramifiedAtlas δ hD hW hδrep hS e qA
    obtain ⟨p, hp⟩ := etaleAtlas_points_surjective v hv y
    obtain ⟨C, D, t, b, w, hAff, hCI, hw⟩ :=
      affineSectionPair_closedChartAt δ hD hW hS e qA hv hu heq p
    let z := Points.map C.chart.inv.hom (schemePoint C.U w)
    refine ⟨C.object, b ≫ a, ⟨C, D, t, rfl, hAff, hCI⟩, z, ?_⟩
    have hcomp := pointsMap_comp C.chart.inv.hom (EtaleSiteHom.φ b).hom
      (schemePoint C.U w)
    have hb : Points.map (EtaleSiteHom.φ b).hom z = y :=
      hcomp.symm.trans (hw.trans hp)
    change Points.map ((EtaleSiteHom.φ b).hom ≫ (EtaleSiteHom.φ a).hom) z = x
    rw [pointsMap_comp, hb, hy]
  exact Precoverage.generate_mem_toGrothendieck hR

end HodgeAtoms.Stack
