module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.finite_stratum
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme_eq_iff
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stack_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids Stacks.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The fibres of a chart on points are the orbits of its scheme of arrows. -/
theorem ofScheme_eq_iff_arrow {Q : StackInGroupoids.{u}} {U R : Scheme.{u}}
    (c : StackInGroupoids.Hom (schemeStack U) Q) (s t : R ⟶ U)
    (sq : IsTwoCartesian (schemeStackMap s) (schemeStackMap t) c c) (x y : U) :
    StackPoints.ofScheme c x = StackPoints.ofScheme c y ↔ ∃ a, s a = x ∧ t a = y := by
  constructor
  · intro h
    obtain ⟨L, _, l, f, g, rfl, rfl, ⟨e⟩⟩ := (StackPoints.ofScheme_eq_iff c x y).mp h
    obtain ⟨a, ⟨i⟩, ⟨j⟩⟩ := exists_lift_of_isTwoCartesian sq L ⟨⟨f⟩⟩ ⟨⟨g⟩⟩ e
    have hi : a.down.as ≫ s = f := i.hom.eq
    have hj : a.down.as ≫ t = g := j.hom.eq
    exact ⟨(show L ⟶ R from a.down.as) l, congrArg (fun k : L ⟶ U => k l) hi, congrArg (fun k : L ⟶ U => k l) hj⟩
  · rintro ⟨a, rfl, rfl⟩
    obtain ⟨cell, _⟩ := sq.exists_lift_isEquivalence
    rw [← StackPoints.ofScheme_precomp c s a, ← StackPoints.ofScheme_precomp c t a]
    exact StackPoints.ofScheme_eq_of_modification cell.hom.as a

/-- A chart of a stack with smooth Noetherian groupoid and locally quasi-finite
stabilizer has a reduced slice over a relatively open stratum of each nonempty
closed subset. The slice pulls back to a finite surjection on chart tests there. -/
theorem exists_stack_slice_finite_on_stratum {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsNoetherian G.objects.left] [IsNoetherian G.arrows.left]
    [Smooth G.source.left] [Smooth G.target.left]
    [LocallyQuasiFinite (stabilizer G).hom]
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack G.objects.left) Q)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) c)
    (he : IsRepresentableWith (HoldsViaSome @Surjective) c)
    (sq : IsTwoCartesian (schemeStackMap G.source.left) (schemeStackMap G.target.left) c c)
    (C : TopologicalSpace.Closeds (StackPoints Q)) (hne : (C : Set (StackPoints Q)).Nonempty) :
    ∃ (C' : TopologicalSpace.Closeds (StackPoints Q)), C' < C ∧
      ∃ (B : Scheme.{u}) (i : B ⟶ G.objects.left), IsReduced B ∧ IsImmersion i ∧
        (∀ b, StackPoints.ofScheme c (i b) ∈ (C : Set (StackPoints Q)) \ (C' : Set (StackPoints Q))) ∧
        ∀ (D : Scheme.{u}) (d : D ⟶ G.objects.left),
          (∀ z, StackPoints.ofScheme c (d z) ∈ (C : Set (StackPoints Q)) \ (C' : Set (StackPoints Q))) →
          ∃ (Y : Scheme.{u}) (f : Y ⟶ D) (g : Y ⟶ B), IsFinite f ∧ Surjective f ∧
            IsTwoCartesian (schemeStackMap f) (schemeStackMap g)
              ((schemeStackMap d).vcomp c) ((schemeStackMap i).vcomp c) := by
  let A : SmoothAtlas Q.toSchPseudofunctor := ⟨_, c, hs, he⟩
  have ho : IsOpenMap (StackPoints.ofScheme c) := smoothAtlas_pointOfScheme_isOpenMap Q A
  have hp : Topology.IsQuotientMap (StackPoints.ofScheme c) :=
    ho.isQuotientMap
      (smoothAtlas_pointOfScheme_continuous Q A) (smoothAtlas_pointOfScheme_surjective Q A)
  obtain ⟨C', hlt, B, i, hr, hi, hm, P, b, a, ha, hfin⟩ :=
    exists_slice_finite_on_stratum G _ hp (ofScheme_eq_iff_arrow c _ _ sq) C hne
  refine ⟨C', hlt, B, i, hr, hi, hm, ?_⟩
  intro D d hd
  have h := isTwoCartesian_paste_left sq (schemePullbackIsTwoCartesian ha.flip)
    (schemeStackMap_comp_eq a G.source.left) rfl
  obtain ⟨hf, he⟩ := hfin D d hd
  let r := a ≫ G.source.left
  refine ⟨_, pullback.snd r d, pullback.fst r d ≫ b, hf, he, ?_⟩
  exact isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap h)
    (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback r d))
    (schemeStackMap_comp_eq _ _) rfl)

end HodgeAtoms.Stack
