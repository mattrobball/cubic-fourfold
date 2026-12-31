module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stack_line_descent_of_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A compatible frame over each reduced chart of a smooth presentation
trivializes the line on integral tests with image in the prescribed locus. -/
theorem contact_trivial_of_reduced_frame {S : Scheme.{u}} {Y Q : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom Y Q)
    (hks : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (hku : IsRepresentableWith (HoldsViaSome @Surjective) k)
    (L : StackFiniteLocallyFreeModule Q)
    (hL : ∀ x t, (L.pullback x).rank t = 1)
    (C : Set (dmFiniteTypeProperStacks.points Q))
    (frame : ∀ (E : Scheme.{u}) [IsReduced E] (x : Y.toSchPseudofunctor.obj ⟨op E⟩),
      (∀ t : E, stackPointsMap k (StackPoints.ofObj x t) ∈ C) →
      let y := (Pseudofunctor.CoGrothendieck.map k).obj ⟨E, x⟩
      ∃ s : L.carrier.val.obj (op y),
        (∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
          L.carrier.val.map a.op s = L.carrier.val.map b.op s) ∧
        ∀ (K : Type u) [Field K] (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
          (a : (⟨Spec (CommRingCat.of K), z⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ y),
          L.carrier.val.map a.op s ≠ 0)
    (X : StackOver S) (g : StackInGroupoids.Hom X.X Q)
    (hg : Set.range (stackPointsMap g) ⊆ C) (W : IntegralClosedSubstack X) :
    Nonempty ((stackFiniteLocallyFree_pullback (W.W.inclusionOver X).left
      (stackFiniteLocallyFree_pullback g L)).carrier ≅
      (stackFiniteLocallyFree_unit (W.W.toStackOver X).X).carrier) := by
  let Wst := (W.W.toStackOver X).X
  let gW : StackInGroupoids.Hom Wst Q := (W.W.inclusionOver X).left.vcomp g
  obtain ⟨U, pU, hpU_et, hpU_surj⟩ := W.etaleAtlas_exists
  have hU_red : IsReduced U := W.etaleAtlases_reduced U pU hpU_et hpU_surj
  let qU : StackInGroupoids.Hom (schemeStack U) Q := pU.vcomp gW
  obtain ⟨E, f, hf_sm, hf_surj, yE, ⟨eIso⟩⟩ :=
    exists_smooth_surjective_atlas_pullback k hks hku qU
  have hE_red : IsReduced E := AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth f
  let uFib : (W.W.toStackOver X).X.toSchPseudofunctor.obj ⟨op E⟩ :=
    (pU.app ⟨op E⟩).toFunctor.obj ⟨⟨f⟩⟩
  let uObj : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck := ⟨E, uFib⟩
  have hpU_sm : IsRepresentableWith (HoldsViaSome @Smooth) pU :=
    ⟨hpU_et.1, hpU_et.2.1, fun T' a => by
      obtain ⟨R, π, het⟩ := hpU_et.2.2 T' a
      exact ⟨R, π, inferInstance⟩⟩
  have hcov : ∀ y : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck,
      ∃ (w : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck) (p : w ⟶ y) (_ : w ⟶ uObj),
        Flat p.base ∧ LocallyOfFinitePresentation p.base ∧ Surjective p.base := by
    intro y
    obtain ⟨V₁, q₁, hq₁_sm, hq₁_surj, u₁, ⟨e₁⟩⟩ :=
      exists_smooth_surjective_atlas_pullback pU hpU_sm hpU_surj
        (pointTrans W.W.toStack.toSchPseudofunctor y.base y.fiber)
    rcases u₁ with ⟨⟨r₁⟩⟩
    let P := Limits.pullback r₁ f
    let pr₁ : P ⟶ V₁ := Limits.pullback.fst r₁ f
    let pr₂ : P ⟶ E := Limits.pullback.snd r₁ f
    have hpr₁_sm : Smooth pr₁ :=
      MorphismProperty.of_isPullback (P := @Smooth)
        (IsPullback.of_hasPullback r₁ f).flip hf_sm
    have hpr₁_surj : Surjective pr₁ :=
      MorphismProperty.of_isPullback (P := @Surjective)
        (IsPullback.of_hasPullback r₁ f).flip hf_surj
    have hp_sm : Smooth (pr₁ ≫ q₁) := inferInstance
    let w : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨P, (W.W.toStack.toSchPseudofunctor.map (pr₁ ≫ q₁).op.toLoc).toFunctor.obj y.fiber⟩
    let p : w ⟶ y := ⟨pr₁ ≫ q₁, 𝟙 _⟩
    let aFib : w.fiber ⟶ (W.W.toStack.toSchPseudofunctor.map pr₂.op.toLoc).toFunctor.obj uFib :=
      (W.W.toStack.toSchPseudofunctor.mapComp q₁.op.toLoc pr₁.op.toLoc).hom.toNatTrans.app y.fiber ≫
        (W.W.toStack.toSchPseudofunctor.map pr₁.op.toLoc).toFunctor.map e₁.inv ≫
        ((Cat.Hom.toNatIso (pU.naturality pr₁.op.toLoc)).inv.app ⟨⟨r₁⟩⟩) ≫
        (pU.app ⟨op P⟩).toFunctor.map (eqToHom (by
          show (ULift.up (Discrete.mk (pr₁ ≫ r₁)) : (schemeStack U).toSchPseudofunctor.obj ⟨op P⟩) =
            ULift.up (Discrete.mk (pr₂ ≫ f))
          rw [Limits.pullback.condition])) ≫
        ((Cat.Hom.toNatIso (pU.naturality pr₂.op.toLoc)).hom.app ⟨⟨f⟩⟩)
    let a : w ⟶ uObj := ⟨pr₂, aFib⟩
    refine ⟨w, p, a, inferInstance, inferInstance, ?_⟩
    change Surjective (pr₁ ≫ q₁)
    infer_instance
  have hmem : ∀ t : E, stackPointsMap k (StackPoints.ofObj yE t) ∈ C := by
    intro t
    rw [stackPointsMap_ofObj_eq, ofObj_eq_of_iso eIso]
    let a := (((W.W.inclusionOver X).left).app ⟨op E⟩).toFunctor.obj uFib
    exact hg ⟨StackPoints.ofObj a t, stackPointsMap_ofObj_eq g a t⟩
  obtain ⟨s, compat, nz⟩ := frame E yE hmem
  let j := Pseudofunctor.CoGrothendieck.map gW
  let y := (Pseudofunctor.CoGrothendieck.map k).obj ⟨E, yE⟩
  let γ : j.obj uObj ⟶ y :=
    ⟨𝟙 E, eIso.inv ≫ (Q.toSchPseudofunctor.mapId ⟨op E⟩).inv.toNatTrans.app _⟩
  let LW := stackFiniteLocallyFree_pullback gW L
  let v : LW.carrier.val.obj (op uObj) := L.carrier.val.map γ.op s
  have comp (w : Wst.toSchPseudofunctor.CoGrothendieck) (a : w ⟶ uObj) :
      LW.carrier.val.map a.op v = L.carrier.val.map (j.map a ≫ γ).op s := by
    let F : Q.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
      L.carrier.val.presheaf ⋙ forget AddCommGrpCat
    exact (ConcreteCategory.congr_hom (F.map_comp γ.op (j.map a).op) s).symm
  let eComp := stackFiniteLocallyFree_pullbackCompIso (W := Wst) (Z := X.X) (Y := Q)
    (W.W.inclusionOver X).left g L
  refine Nonempty.map (fun e => eComp ≪≫ e)
    (stackFiniteLocallyFree_iso_unit_of_fppf_cover_section LW
      (stackFiniteLocallyFree_pullback_rank gW L 1 hL) uObj hcov v ?_ ?_)
  · intro w a b
    rw [comp w a, comp w b]
    exact compat _ _ _
  intro K _ f
  rw [comp]
  exact nz K _ _

end HodgeAtoms.Stack
