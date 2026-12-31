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
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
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

/-- Every point locally maps to the point of an embedding chart. -/
theorem exists_embeddingChartPointCover (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (hLft : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S),
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (x : X.toSchPseudofunctor.CoGrothendieck) :
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ∃ c : RelativeConeEmbeddingChart p, Nonempty (restrictPoint x f ⟶ c.point) := by
  obtain ⟨t, _, m', _, hm', _, _⟩ := exists_schemePointObject_of_point x
  let p₀ : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨x.base, (t.app ⟨op x.base⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 x.base)))⟩
  have hp₀ : schemePointObject t = p₀ := schemePointObject_eq_of_fiber_eq rfl rfl
  have hpoint : ∀ z : x.base, ∃ (V : Scheme.{0}) (g : V ⟶ x.base),
      Etale g ∧ z ∈ Set.range g ∧
        ∃ c : RelativeConeEmbeddingChart p, Nonempty (restrictPoint x g ⟶ c.point) := by
    intro z
    obtain ⟨c, R, y, hy⟩ := dmToArtin_relativeConeEmbeddingCharts hX hS p hLft x.base t z
    obtain ⟨_, hR₀⟩ := ((isRepresentableWith_iff _).1 c.etale).2.2 x.base t
    have hR : HoldsViaSome @Etale R.toBase := holdsViaSome_toBase_of_spaceRep_iso hR₀
    obtain ⟨π, hEt⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
    let V : Scheme.{0} := π.U
    let g : V ⟶ x.base := yoneda.preimage (π.a ≫ R.toBase)
    have hgMap : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage (π.a ≫ R.toBase)
    have hz : z ∈ Set.range g := by
      obtain ⟨v, hv⟩ := etaleAtlas_points_surjective π.a π.isEtaleAtlas y
      refine ⟨v, schemePoint_injective x.base ?_⟩
      calc schemePoint x.base (g v)
          = Points.map (yoneda.map g) (schemePoint V v) := (schemePoint_map g v).symm
        _ = Points.map (π.a ≫ R.toBase) (schemePoint V v) := by rw [hgMap]
        _ = Points.map R.toBase (Points.map π.a (schemePoint V v)) := pointsMap_comp π.a R.toBase _
        _ = Points.map R.toBase y := congrArg (Points.map R.toBase) hv
        _ = schemePoint x.base z := hy
    let s : R.space.obj (op V) := π.a.app (op V) (𝟙 V)
    let obj := R.objOf s
    let u : V ⟶ c.U := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj c.U) (op V) obj.fst
    have hfst : obj.fst = ULift.up (Discrete.mk u) :=
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj c.U) (op V)).symm_apply_apply
        obj.fst).symm
    have hsnd_base : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj x.base) (op V) obj.snd = g := by
      rw [← R.toBase_app (op V) s]
      have h1 : R.toBase.app (op V) (π.a.app (op V) (𝟙 V)) =
          (π.a ≫ R.toBase).app (op V) (𝟙 V) := rfl
      rw [h1, ← hgMap]
      exact Category.id_comp g
    have hsnd : obj.snd = ULift.up (Discrete.mk g) :=
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj x.base) (op V)).symm_apply_apply
        obj.snd).symm.trans
        (congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj x.base) (op V)).symm
          hsnd_base)
    let q : X.toSchPseudofunctor.CoGrothendieck :=
      ⟨V, (t.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk g))⟩
    let ψ : q ⟶ p₀ :=
      ⟨g, (t.app ⟨op V⟩).toFunctor.map
          (eqToHom (congrArg (fun k => ULift.up (Discrete.mk k)) (Category.comp_id g).symm)) ≫
        (t.naturality g.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 x.base)))⟩
    have hbaseAux : ∀ (y₀ : X.toSchPseudofunctor.CoGrothendieck) (h : y₀ = p₀) (f : y₀ ⟶ x),
        HEq f.base (𝟙 x.base) → (ψ ≫ eqToHom h.symm ≫ f).base = g := by
      rintro _ rfl f hf
      have hf' : f.base = 𝟙 x.base := eq_of_heq hf
      change g ≫ (𝟙 x.base ≫ f.base) = g
      rw [Category.id_comp, hf', Category.comp_id]
    have hbase : (ψ ≫ eqToHom hp₀.symm ≫ m').base = g :=
      hbaseAux (schemePointObject t) hp₀ m' (heq_of_eq hm')
    obtain ⟨σ, _⟩ := exists_restrictPoint_section (ψ ≫ eqToHom hp₀.symm ≫ m')
    obtain ⟨τ, _⟩ := exists_restrictPoint_lift (restrictPointMap x g)
      (ψ ≫ eqToHom hp₀.symm ≫ m').base (𝟙 V) (by rw [Category.id_comp, hbase])
    let e₁ : (t.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
        (c.toSource.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk u)) :=
      eqToIso (congrArg (t.app ⟨op V⟩).toFunctor.obj hsnd.symm) ≪≫
        obj.iso.symm ≪≫
        eqToIso (congrArg (c.toSource.app ⟨op V⟩).toFunctor.obj hfst)
    let η : q ⟶ c.pointAt u := (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor V).map e₁.hom
    exact ⟨V, g, hEt, hz, c, ⟨τ ≫ σ ≫ η ≫ c.pointAtHom u⟩⟩
  choose V g hEt hz hc using hpoint
  refine ⟨Sieve.ofArrows V g, HodgeAtoms.ofArrows_mem_fppfTopology_of_etale g hEt
    (fun z => ⟨z, hz z⟩), ?_⟩
  intro T f hf
  obtain ⟨z, h, hh⟩ := Sieve.ofArrows.exists hf
  obtain ⟨c, ⟨φ⟩⟩ := hc z
  obtain ⟨σ, _⟩ := exists_restrictPoint_lift (restrictPointMap x f) (g z) h hh.symm
  exact ⟨c, ⟨σ ≫ φ⟩⟩

end HodgeAtoms.Stack
