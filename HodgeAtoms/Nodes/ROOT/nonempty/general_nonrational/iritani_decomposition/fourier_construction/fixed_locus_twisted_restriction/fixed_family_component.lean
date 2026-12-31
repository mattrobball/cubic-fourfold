module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
public import Mathlib.Algebra.DualNumber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stack_complex_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_lift_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_base
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.stable_closed
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Ms[" Y ", " hT ", " s "]" => stableMapEquivariantChowStack Y T hT 2 s (𝟙 T)

/-- A family `z` over `F` of two-marked stable maps with marked values two fixed closed subvarieties
`i₀`, `i₁`, such that stable maps and first-order families with both values in these subvarieties are
determined by the first value. Then one component of the fixed stack is `F`, embedded by the first
value, and no other component has both values in the subvarieties. -/
@[blueprint "HodgeAtoms.stableMapFixed_component_of_family"]
theorem stableMapFixed_component_of_family (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] (hT : IsSplitTorusOver T)
    (s : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i₀ i₁ : F.over ⟶ Y.over) [IsClosedImmersion i₀.left] [IsClosedImmersion i₁.left]
    (fix₀ : (∀ t : 𝟙_ (Over S) ⟶ (T).X, i₀.left ≫
      ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left = i₀.left))
    (fix₁ : (∀ t : 𝟙_ (Over S) ⟶ (T).X, i₁.left ≫
      ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left = i₁.left))
    (mot₀ : (∃ t : 𝟙_ (Over S) ⟶ (T).X,
      let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
      ∃ (ca : i₀.left ≫ a = 𝟙 _ ≫ i₀.left) (cb : i₀.left ≫ 𝟙 Y.scheme = 𝟙 _ ≫ i₀.left),
        let M : F.scheme.Modules := i₀.left.conormal.obj
        let A : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap ca
        let B : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap cb
        Epi (A - B)))
    (mot₁ : (∃ t : 𝟙_ (Over S) ⟶ (T).X,
      let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
      ∃ (ca : i₁.left ≫ a = 𝟙 _ ≫ i₁.left) (cb : i₁.left ≫ 𝟙 Y.scheme = 𝟙 _ ≫ i₁.left),
        let M : F.scheme.Modules := i₁.left.conormal.obj
        let A : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap ca
        let B : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap cb
        Epi (A - B))) :
    let Ms := Ms[Y, hT, s]
    let ev := fun m : Fin 2 => (stableMapMarkedEvaluationOver Y T hT 2 s (𝟙 T) m).left
    ∀ z : Ms.toStackOver.X.toSchPseudofunctor.obj ⟨op F.scheme⟩,
      ((Ms.toStackOver.toBase.app ⟨op F.scheme⟩).toFunctor.obj z).down.as = F.structureMap →
      (((ev 0).app ⟨op F.scheme⟩).toFunctor.obj z).down.as = i₀.left →
      (((ev 1).app ⟨op F.scheme⟩).toFunctor.obj z).down.as = i₁.left →
    (∀ v v' : Ms.toStackOver.X.toSchPseudofunctor.obj ⟨op S⟩,
      ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj v).down.as = 𝟙 S →
      (∃ l : S ⟶ F.scheme, l ≫ i₀.left = (((ev 0).app ⟨op S⟩).toFunctor.obj v).down.as) →
      (∃ l : S ⟶ F.scheme, l ≫ i₁.left = (((ev 1).app ⟨op S⟩).toFunctor.obj v).down.as) →
      (∃ l : S ⟶ F.scheme, l ≫ i₁.left = (((ev 1).app ⟨op S⟩).toFunctor.obj v').down.as) →
      (((ev 0).app ⟨op S⟩).toFunctor.obj v).down.as =
        (((ev 0).app ⟨op S⟩).toFunctor.obj v').down.as →
      Nonempty (v ≅ v') ∧ Subsingleton (v ⟶ v')) →
    let Dn := Spec (CommRingCat.of (DualNumber ℂ))
    (∀ v v' : Ms.toStackOver.X.toSchPseudofunctor.obj ⟨op Dn⟩,
      ((Ms.toStackOver.toBase.app ⟨op Dn⟩).toFunctor.obj v).down.as =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) →
      (∃ l : Dn ⟶ F.scheme, l ≫ i₀.left = (((ev 0).app ⟨op Dn⟩).toFunctor.obj v).down.as) →
      (∃ l : Dn ⟶ F.scheme, l ≫ i₁.left = (((ev 1).app ⟨op Dn⟩).toFunctor.obj v).down.as) →
      (∃ l : Dn ⟶ F.scheme, l ≫ i₁.left = (((ev 1).app ⟨op Dn⟩).toFunctor.obj v').down.as) →
      (((ev 0).app ⟨op Dn⟩).toFunctor.obj v).down.as =
        (((ev 0).app ⟨op Dn⟩).toFunctor.obj v').down.as →
      Nonempty (v ≅ v')) →
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData Ms.stack Ms.action)
      (Inc : ∀ c : ConnectedComponents (StackPoints R.stackOver.X),
        FixedComponentLocalizationInclusion Ms R.toOriginalOver c),
    let e := fun (m : Fin 2) (c : ConnectedComponents (StackPoints R.stackOver.X)) =>
      (Inc c).component.left.vcomp (R.toOriginalOver.left.vcomp (ev m))
    ∃ d, Stack.IsClosedImmersion (e 0 d) ∧
      (∀ (Z : Scheme.{0}) (h : Z ⟶ Y.scheme),
        (∃ v, (((e 0 d).app ⟨op Z⟩).toFunctor.obj v).down.as = h) ↔
          ∃ l : Z ⟶ F.scheme, l ≫ i₀.left = h) ∧
      (∀ (Z : Scheme.{0}) (v), ∃ l : Z ⟶ F.scheme,
        (((e 0 d).app ⟨op Z⟩).toFunctor.obj v).down.as = l ≫ i₀.left ∧
        (((e 1 d).app ⟨op Z⟩).toFunctor.obj v).down.as = l ≫ i₁.left) ∧
      ∀ c ≠ d, ∀ v, ¬ ∃ l l' : S ⟶ F.scheme,
        (((e 0 c).app ⟨op S⟩).toFunctor.obj v).down.as = l ≫ i₀.left ∧
        (((e 1 c).app ⟨op S⟩).toFunctor.obj v).down.as = l' ≫ i₁.left := by
  classical
  intro Ms ev z hzb hz₀ hz₁ hpt Dn hdual
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R Inc e
  let G := fun c => StackOver.ofSlice (Inc c).stack.val (Inc c).stack.property.1
    (Inc c).stack.property.2
  let q : ∀ c, StackInGroupoids.Hom (G c).X Ms.toStackOver.X := fun c =>
    (Inc c).component.left.vcomp R.toOriginalOver.left
  have hq : ∀ c Z, ((q c).app ⟨op Z⟩).toFunctor.Faithful ∧ ((q c).app ⟨op Z⟩).toFunctor.Full := by
    intro c Z
    have h₁ := isClosedImmersion_fibrewise_fullyFaithful (Inc c).component.left
      (isStackConnectedComponentInclusion_isClosedImmersion (Inc c).isComponent) Z
    have h₂ := isClosedImmersion_fibrewise_fullyFaithful R.toOriginalOver.left
      (stableMapFixedStack_closedImmersion 1 Y 2 s R) Z
    have := h₁.1; have := h₁.2; have := h₂.1; have := h₂.2
    exact ⟨inferInstanceAs ((((Inc c).component.left.app ⟨op Z⟩).toFunctor ⋙
      (R.toOriginalOver.left.app ⟨op Z⟩).toFunctor).Faithful),
      inferInstanceAs ((((Inc c).component.left.app ⟨op Z⟩).toFunctor ⋙
      (R.toOriginalOver.left.app ⟨op Z⟩).toFunctor).Full)⟩
  have hbase : ∀ c Z (v : (G c).X.toSchPseudofunctor.obj ⟨op Z⟩),
      ((Ms.toStackOver.toBase.app ⟨op Z⟩).toFunctor.obj
        (((q c).app ⟨op Z⟩).toFunctor.obj v)).down.as =
      (((G c).toBase.app ⟨op Z⟩).toFunctor.obj v).down.as := fun c Z v =>
    (stackOverHom_base R.toOriginalOver Z _).trans (stackOverHom_base (Inc c).component Z v)
  -- the family lies in the fixed stack, and in one component of it
  obtain ⟨w₁, ⟨e₁⟩⟩ := stableMapFixed_lift_of_points Y hT 2 s F.over z hzb (by
    intro x t v hv hm
    have hx : ∀ m : Fin 2, (((ev m).app ⟨op S⟩).toFunctor.obj
        ((Ms.toStackOver.X.toSchPseudofunctor.map x.left.op.toLoc).toFunctor.obj z)).down.as =
        x.left ≫ (((ev m).app ⟨op F.scheme⟩).toFunctor.obj z).down.as := fun m =>
      stackMapToScheme_restrict (ev m) x.left z
    have h₀ := hm 0
    have h₁ := hm 1
    have hz₀' : (((ev 0).app ⟨op F.over.left⟩).toFunctor.obj z).down.as = i₀.left := hz₀
    have hz₁' : (((ev 1).app ⟨op F.over.left⟩).toFunctor.obj z).down.as = i₁.left := hz₁
    rw [hz₀', fix₀ t] at h₀
    rw [hz₁', fix₁ t] at h₁
    refine (hpt v _ hv ⟨x.left, h₀.symm⟩ ⟨x.left, h₁.symm⟩ ⟨x.left, ?_⟩ ?_).1
    · exact (congrArg (x.left ≫ ·) hz₁).symm.trans (hx 1).symm
    · exact h₀.trans ((congrArg (x.left ≫ ·) hz₀).symm.trans (hx 0).symm)) R
  have : ConnectedSpace F.scheme := inferInstance
  obtain ⟨d, w, ⟨e₂⟩⟩ := bigJFixed_component_factor R.stackOver G (fun c => (Inc c).component)
    (fun c => (Inc c).isComponent) F.scheme w₁
  let ew : ((q d).app ⟨op F.scheme⟩).toFunctor.obj w ≅ z :=
    (R.toOriginalOver.left.app ⟨op F.scheme⟩).toFunctor.mapIso e₂ ≪≫ e₁
  have hw₀ : (((e 0 d).app ⟨op F.scheme⟩).toFunctor.obj w).down.as = i₀.left :=
    (stackMapToScheme_iso (ev 0) ew).trans hz₀
  have hw₁ : (((e 1 d).app ⟨op F.scheme⟩).toFunctor.obj w).down.as = i₁.left :=
    (stackMapToScheme_iso (ev 1) ew).trans hz₁
  let wr : ∀ {Z : Scheme.{0}} (l : Z ⟶ F.scheme), (G d).X.toSchPseudofunctor.obj ⟨op Z⟩ :=
    fun l => ((G d).X.toSchPseudofunctor.map l.op.toLoc).toFunctor.obj w
  have hwr₀ : ∀ {Z : Scheme.{0}} (l : Z ⟶ F.scheme),
      (((e 0 d).app ⟨op Z⟩).toFunctor.obj (wr l)).down.as = l ≫ i₀.left := fun l =>
    (stackMapToScheme_restrict (e 0 d) l w).trans (congrArg (l ≫ ·) hw₀)
  have hwr₁ : ∀ {Z : Scheme.{0}} (l : Z ⟶ F.scheme),
      (((e 1 d).app ⟨op Z⟩).toFunctor.obj (wr l)).down.as = l ≫ i₁.left := fun l =>
    (stackMapToScheme_restrict (e 1 d) l w).trans (congrArg (l ≫ ·) hw₁)
  obtain ⟨x₀⟩ : Nonempty (ComplexPoint F.over) := inferInstance
  have fac₀ := stableMapFixed_evaluation_factors Y hT 2 s 0 R.toOriginalOver (Inc d) F i₀ mot₀
    (wr x₀.left) ⟨x₀.left, (hwr₀ _).symm⟩
  have fac₁ := stableMapFixed_evaluation_factors Y hT 2 s 1 R.toOriginalOver (Inc d) F i₁ mot₁
    (wr x₀.left) ⟨x₀.left, (hwr₁ _).symm⟩
  have hcl : Stack.IsClosedImmersion (e 0 d) := by
    refine stableMapFixed_evaluation_isClosedImmersion Y hT 2 s 0 R.toOriginalOver (Inc d) ?_ ?_
    · intro v v' hv h
      obtain ⟨⟨i⟩, hs⟩ := hpt (((q d).app ⟨op S⟩).toFunctor.obj v)
        (((q d).app ⟨op S⟩).toFunctor.obj v') ((hbase d S v).trans hv) (fac₀ S v) (fac₁ S v)
        (fac₁ S v') h
      have := (hq d S).1
      have := (hq d S).2
      exact ⟨⟨((q d).app ⟨op S⟩).toFunctor.preimageIso i⟩,
        ⟨fun a b => ((q d).app ⟨op S⟩).toFunctor.map_injective (Subsingleton.elim _ _)⟩⟩
    · intro v v' hv h
      obtain ⟨i⟩ := hdual (((q d).app ⟨op Dn⟩).toFunctor.obj v)
        (((q d).app ⟨op Dn⟩).toFunctor.obj v') ((hbase d Dn v).trans hv) (fac₀ Dn v) (fac₁ Dn v)
        (fac₁ Dn v') h
      have := (hq d Dn).1
      have := (hq d Dn).2
      exact ⟨((q d).app ⟨op Dn⟩).toFunctor.preimageIso i⟩
  refine ⟨d, hcl, ?_, ?_, ?_⟩
  · intro Z h
    constructor
    · rintro ⟨v, rfl⟩
      exact fac₀ Z v
    · rintro ⟨l, rfl⟩
      exact ⟨wr l, hwr₀ l⟩
  · intro Z v
    obtain ⟨l, hl⟩ := fac₀ Z v
    refine ⟨l, hl.symm, ?_⟩
    have hf := isClosedImmersion_fibrewise_fullyFaithful (e 0 d) hcl Z
    have := hf.2
    have h : ((e 0 d).app ⟨op Z⟩).toFunctor.obj v = ((e 0 d).app ⟨op Z⟩).toFunctor.obj (wr l) :=
      congrArg (fun a => ULift.up (Discrete.mk a)) (hl.symm.trans (hwr₀ l).symm)
    have a : v ⟶ wr l := ((e 0 d).app ⟨op Z⟩).toFunctor.preimage (eqToHom h)
    exact (hom_eq (yoneda.obj Y.scheme) (((e 1 d).app ⟨op Z⟩).toFunctor.map a)).trans (hwr₁ l)
  · rintro c hc v ⟨l, l', h₀, h₁⟩
    apply hc
    have f₀ := stableMapFixed_evaluation_factors Y hT 2 s 0 R.toOriginalOver (Inc c) F i₀ mot₀ v
      ⟨l, h₀.symm⟩
    have f₁ := stableMapFixed_evaluation_factors Y hT 2 s 1 R.toOriginalOver (Inc c) F i₁ mot₁ v
      ⟨l', h₁.symm⟩
    obtain ⟨u, hu⟩ := stack_exists_complexPoint (G c) (Inc c).isDM v
    obtain ⟨a, ha⟩ := f₀ S u
    obtain ⟨⟨i⟩, -⟩ := hpt (((q c).app ⟨op S⟩).toFunctor.obj u)
      (((q d).app ⟨op S⟩).toFunctor.obj (wr a)) ((hbase c S u).trans hu) ⟨a, ha⟩ (f₁ S u)
      ⟨a, (hwr₁ a).symm⟩ (ha.symm.trans (hwr₀ a).symm)
    have hR := isClosedImmersion_fibrewise_fullyFaithful R.toOriginalOver.left
      (stableMapFixedStack_closedImmersion 1 Y 2 s R) S
    have := hR.1
    have := hR.2
    let i' : ((Inc c).component.left.app ⟨op S⟩).toFunctor.obj u ≅
        ((Inc d).component.left.app ⟨op S⟩).toFunctor.obj (wr a) :=
      (R.toOriginalOver.left.app ⟨op S⟩).toFunctor.preimageIso i
    let o : S := IsLocalRing.closedPoint ℂ
    have hcomp : ∀ (c) (u : (G c).X.toSchPseudofunctor.obj ⟨op S⟩),
        ConnectedComponents.mk (StackPoints.ofObj (X := R.stackOver.X)
          (((Inc c).component.left.app ⟨op S⟩).toFunctor.obj u) o) = c := by
      intro c u
      have h := isStackConnectedComponentInclusion_range_eq (Inc c).isComponent
      have : StackPoints.ofObj (X := R.stackOver.X)
          (((Inc c).component.left.app ⟨op S⟩).toFunctor.obj u) o ∈
          Set.range (stackPointsMap (Inc c).component.left) :=
        ⟨StackPoints.ofObj u o, stackPointsMap_ofObj_eq _ _ _⟩
      rw [h] at this
      exact this
    exact (hcomp c u).symm.trans ((congrArg ConnectedComponents.mk
      (stackPoints_ofObj_eq_of_iso i' o)).trans (hcomp d (wr a)))

end HodgeAtoms
