module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.space_rep_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-! # Open and closed substacks through their loci on test schemes

A representable open inclusion of a substack cuts out an open subscheme of every test scheme,
and a property of objects which is cut out by open and closed subschemes of every test scheme
is an open and closed substack.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- A closed substack with a representable open inclusion cuts out an open subscheme of every
test scheme. -/
theorem ClosedSubstack.exists_opens_mem_iff {B : Scheme.{u}} (Y : StackOver B)
    (Z : ClosedSubstack Y.X)
    (hZ : representableOpenImmersion Y.X.toSchPseudofunctor
      (Z.toStackOver Y).X.toSchPseudofunctor (Z.inclusionOver Y).left)
    (T : Scheme.{u}) (x : Y.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ W : T.Opens, ∀ (V : Scheme.{u}) (g : V ⟶ T),
      Z.objects.prop ⟨op V⟩ ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
        ∀ v : V, g v ∈ W := by
  let P : Y.X.toSchPseudofunctor.ObjectProperty := Z.objects
  have : P.IsClosedUnderIsomorphisms := Z.isClosedUnderIsomorphisms
  have : P.IsClosedUnderMapObj := Z.isClosedUnderMapObj
  let f : (Z.toStackOver Y).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    (Z.inclusionOver Y).left
  let hff := closedSubstack_inclusionOver_fullyFaithful Y Z
  let t : StackInGroupoids.Hom (schemeStack T) Y.X := pointTrans Y.X.toSchPseudofunctor T x
  have ht : ∀ (V : Scheme.{u}) (g : V ⟶ T),
      Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅
        (Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) := fun _ _ => ⟨Iso.refl _⟩
  obtain ⟨_, _, hrep⟩ := (representableOpenImmersion_iff f).mp hZ
  obtain ⟨R, U, e, hj⟩ := hrep T t
  let j : U ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
  have : IsOpenImmersion j := hj
  have hjmap : yoneda.map j = e.inv ≫ R.toBase := yoneda.map_preimage _
  refine ⟨j.opensRange, fun V g => ⟨fun hg v => ?_, fun hg => ?_⟩⟩
  · let i : Spec (V.residueField v) ⟶ V := V.fromSpecResidueField v
    obtain ⟨e₁⟩ := ht (Spec (V.residueField v)) (i ≫ g)
    have h₁ : P.prop ⟨op (Spec (V.residueField v))⟩
        ((Y.X.toSchPseudofunctor.map (i ≫ g).op.toLoc).toFunctor.obj x) := by
      have h₂ := P.map_obj (f := i.op.toLoc) hg
      exact (P.prop ⟨op (Spec (V.residueField v))⟩).prop_of_iso
        ((Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapComp g.op.toLoc i.op.toLoc)).app x).symm h₂
    have h₃ : P.prop ⟨op (Spec (V.residueField v))⟩
        ((t.app ⟨op (Spec (V.residueField v))⟩).toFunctor.obj ⟨⟨i ≫ g⟩⟩) :=
      (P.prop ⟨op (Spec (V.residueField v))⟩).prop_of_iso e₁.symm h₁
    let c : CategoricalPullback (f.app ⟨op (Spec (V.residueField v))⟩).toFunctor
        (t.app ⟨op (Spec (V.residueField v))⟩).toFunctor :=
      { fst := ⟨_, h₃⟩
        snd := ⟨⟨i ≫ g⟩⟩
        iso := Iso.refl _ }
    let p := R.pointOf c
    have hp : R.toBase.app (op (Spec (V.residueField v))) p = i ≫ g := by
      rw [R.toBase_pointOf]
      rfl
    let q : Spec (V.residueField v) ⟶ U := e.hom.app (op (Spec (V.residueField v))) p
    have hq : q ≫ j = i ≫ g := by
      have h₄ := congrArg (fun m => m.app (op (Spec (V.residueField v))) q) hjmap
      refine h₄.trans ?_
      have h₅ : e.inv.app (op (Spec (V.residueField v))) q = p :=
        e.hom_inv_id_app_apply (op (Spec (V.residueField v))) p
      change R.toBase.app (op (Spec (V.residueField v)))
        (e.inv.app (op (Spec (V.residueField v))) q) = i ≫ g
      rw [h₅, hp]
    have hpt : ∀ s : Spec (V.residueField v), g v ∈ j.opensRange := by
      intro s
      refine ⟨q s, ?_⟩
      have h₆ := congrArg (fun m : Spec (V.residueField v) ⟶ T => m s) hq
      simp only [Scheme.Hom.comp_apply] at h₆
      rw [h₆]
      exact congrArg g (V.fromSpecResidueField_apply v s)
    exact hpt (IsLocalRing.closedPoint (V.residueField v))
  · have hr : Set.range g ⊆ Set.range j := by
      rintro _ ⟨v, rfl⟩
      exact hg v
    let g' : V ⟶ U := IsOpenImmersion.lift j g hr
    have hg' : g' ≫ j = g := IsOpenImmersion.lift_fac j g hr
    let p : R.space.obj (op V) := e.inv.app (op V) g'
    have hp : R.toBase.app (op V) p = g := by
      have h₄ := congrArg (fun m => m.app (op V) g') hjmap
      exact h₄.symm.trans hg'
    let c := (R.equiv (op V)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op V))) from ⟨⟨p⟩⟩)
    have hsnd : c.snd = ⟨⟨g⟩⟩ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op V)).injective
      exact (R.toBase_app (op V) p).symm.trans hp
    obtain ⟨e₁⟩ := ht V g
    have h₅ : P.prop ⟨op V⟩ ((f.app ⟨op V⟩).toFunctor.obj c.fst) := c.fst.property
    exact (P.prop ⟨op V⟩).prop_of_iso
      (c.iso ≪≫ (t.app ⟨op V⟩).toFunctor.mapIso (eqToIso hsnd) ≪≫ e₁) h₅

/-- A property of objects of a stack that is cut out on every test scheme by an open and closed
subscheme is a stack whose inclusion is a closed immersion and a representable open immersion. -/
theorem exists_isStack_isClosedImmersion_of_clopen_loci {Y : StackInGroupoids.{u}}
    (P : Y.toSchPseudofunctor.ObjectProperty)
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderMapObj]
    (hW : ∀ (T : Scheme.{u}) (x : Y.toSchPseudofunctor.obj ⟨op T⟩), ∃ W : T.Opens,
      IsClosed (W : Set T) ∧ ∀ (V : Scheme.{u}) (g : V ⟶ T),
        P.prop ⟨op V⟩ ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
          ∀ v : V, g v ∈ W) :
    ∃ hs : P.fullsubcategory.IsStack Scheme.fppfTopology,
      IsClosedImmersion (X := ⟨P.fullsubcategory,
        objectProperty_fullsubcategory_isGroupoid Y P, hs⟩) (Y := Y) P.ι ∧
      representableOpenImmersion Y.toSchPseudofunctor P.fullsubcategory P.ι := by
  have hYstack : Y.toSchPseudofunctor.IsStack Scheme.fppfTopology := Y.isStack
  have hGrp : ∀ S : Scheme.{u}ᵒᵖ, IsGroupoid (Y.toSchPseudofunctor.obj ⟨S⟩) := fun S =>
    Y.isGroupoid S.unop
  have hs : P.fullsubcategory.IsStack Scheme.fppfTopology := by
    rw [SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology hGrp P]
    intro T x R hR h
    obtain ⟨W, _, hiff⟩ := hW T x
    have hall : ∀ t : T, (𝟙 T : T ⟶ T) t ∈ W := by
      intro t
      obtain ⟨V, g, hg, v, hv⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR t
      have h₁ := (hiff V g).mp (h g hg) v
      rw [hv] at h₁
      simpa using h₁
    exact (P.prop ⟨op T⟩).prop_of_iso
      ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op T⟩)).app x) ((hiff T (𝟙 T)).mpr hall)
  let Z : StackInGroupoids.{u} :=
    ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Y P, hs⟩
  let f : StackInGroupoids.Hom Z Y := P.ι
  have hrep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
      ∃ (R : SpaceRep f t) (W : T.Opens) (e : yoneda.obj W.toScheme ≅ R.space),
        IsClosed (W : Set T) ∧ e.hom ≫ R.toBase = yoneda.map W.ι := by
    intro T t
    let x : Y.toSchPseudofunctor.obj ⟨op T⟩ := (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    obtain ⟨W, hWc, hiff⟩ := hW T x
    have ht : ∀ (V : Scheme.{u}) (g : V ⟶ T),
        Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅
          (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) := by
      intro V g
      have h₁ := (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
      have h₂ : (((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) :
            (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩) = ⟨⟨g⟩⟩ := by
        change (⟨⟨g ≫ 𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (V ⟶ T))) = ⟨⟨g⟩⟩
        rw [Category.comp_id]
      exact ⟨(t.app ⟨op V⟩).toFunctor.mapIso (eqToIso h₂.symm) ≪≫ h₁⟩
    have hMem : ∀ (V : Scheme.{u}) (g : V ⟶ T),
        (∃ z : Z.toSchPseudofunctor.obj ⟨op V⟩,
          Nonempty ((f.app ⟨op V⟩).toFunctor.obj z ≅ (t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩)) ↔
        ∀ v : V, g v ∈ W.carrier := by
      intro V g
      obtain ⟨e₁⟩ := ht V g
      constructor
      · rintro ⟨z, ⟨e₂⟩⟩
        exact (hiff V g).mp ((P.prop ⟨op V⟩).prop_of_iso (e₂ ≪≫ e₁) z.property)
      · intro h
        exact ⟨⟨_, (P.prop ⟨op V⟩).prop_of_iso e₁.symm ((hiff V g).mpr h)⟩, ⟨Iso.refl _⟩⟩
    obtain ⟨R, e, he⟩ := spaceRep_open_of_fullyFaithful f
      (fun b => (ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)).full)
      (fun b => (ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)).faithful) T t W hMem
    exact ⟨R, W, e, hWc, he⟩
  refine ⟨hs, ⟨Z.isGroupoid, Y.isGroupoid, fun T t => ?_⟩,
    (representableOpenImmersion_iff f).mpr ⟨Z.isGroupoid, Y.isGroupoid, fun T t => ?_⟩⟩
  · obtain ⟨R, W, e, hWc, he⟩ := hrep T t
    have hC : AlgebraicGeometry.IsClosedImmersion W.ι :=
      AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion W.ι
        (by rw [Scheme.Opens.range_ι]; exact hWc)
    have hrel : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
        (e.hom ≫ R.toBase) := by
      rw [he]
      exact MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion)
        (F := yoneda) hC
    have : (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion).RespectsIso :=
      MorphismProperty.relative_respectsIso @AlgebraicGeometry.IsClosedImmersion
    exact ⟨R, (MorphismProperty.cancel_left_of_respectsIso
      (P := MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) e.hom R.toBase).mp hrel⟩
  · obtain ⟨R, W, e, _, he⟩ := hrep T t
    have hEq : yoneda.preimage (e.symm.inv ≫ R.toBase) = W.ι := by
      apply yoneda.map_injective
      rw [Functor.map_preimage]
      exact he
    refine ⟨R, W.toScheme, e.symm, ?_⟩
    rw [hEq]
    infer_instance

/-- The pieces of a finite clopen partition are cut out on every test scheme by open and closed
subschemes. -/
theorem ConePresentationPartition.exists_clopen_mem_iff {B : Scheme.{u}} {Y : StackOver B}
    {ι : Type v} [Finite ι] (part : ConePresentationPartition Y ι) (i : ι) (T : Scheme.{u})
    (x : Y.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ W : T.Opens, IsClosed (W : Set T) ∧ ∀ (V : Scheme.{u}) (g : V ⟶ T),
      (part.piece i).objects.prop ⟨op V⟩
          ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔ ∀ v : V, g v ∈ W := by
  choose W hW using fun j =>
    ClosedSubstack.exists_opens_mem_iff Y (part.piece j) (part.isOpen j) T x
  have key : ∀ s : T, ∃ a : StackFieldPoint Y.X.toSchPseudofunctor,
      ∀ j, s ∈ W j ↔ (part.piece j).objects.prop ⟨op a.S⟩ a.x := by
    intro s
    let g : Spec (T.residueField s) ⟶ T := T.fromSpecResidueField s
    refine ⟨⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x⟩, fun j => ?_⟩
    have hg : ∀ v : Spec (T.residueField s), g v = s := fun v =>
      T.fromSpecResidueField_apply s v
    refine ⟨fun h => (hW j _ g).mpr (fun v => ?_), fun h => ?_⟩
    · rw [hg v]
      exact h
    · obtain ⟨v⟩ : Nonempty (Spec (T.residueField s)) := inferInstance
      have h₁ := (hW j _ g).mp h v
      rwa [hg v] at h₁
  have cover : ∀ s : T, ∃ j, s ∈ W j := by
    intro s
    obtain ⟨a, ha⟩ := key s
    have hp : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints Y.X) ∈
        (⋃ j, (Set.range (points_map_continuous ((part.piece j).inclusionOver Y).left).choose :
          Set (StackPoints Y.X))) := by
      rw [part.covers]
      exact Set.mem_univ _
    obtain ⟨j, z, hz⟩ := Set.mem_iUnion.mp hp
    induction z using Quot.ind with
    | mk b =>
      refine ⟨j, (ha j).mpr ?_⟩
      exact ClosedSubstack.mem_of_points_eq (part.piece j) a
        ⟨b.S, b.isSpecOfField, b.x.obj⟩
        (hz.symm.trans (pointsMap_mk ((part.piece j).inclusionOver Y).left b.S b.isSpecOfField b.x))
        b.x.property
  have disj : ∀ s : T, ∀ j k, s ∈ W j → s ∈ W k → j = k := by
    intro s j k hj hk
    obtain ⟨a, ha⟩ := key s
    have mem : ∀ l, (part.piece l).objects.prop ⟨op a.S⟩ a.x →
        (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints Y.X) ∈
          Set.range (points_map_continuous ((part.piece l).inclusionOver Y).left).choose := by
      intro l hl
      exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hl⟩⟩,
        pointsMap_mk ((part.piece l).inclusionOver Y).left a.S a.isSpecOfField _⟩
    by_contra hjk
    exact Set.disjoint_left.mp (part.disjoint hjk) (mem j ((ha j).mp hj)) (mem k ((ha k).mp hk))
  refine ⟨W i, ?_, fun V g => hW i V g⟩
  have hc : (W i : Set T)ᶜ = ⋃ j ∈ {j | j ≠ i}, (W j : Set T) := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop]
    refine ⟨fun h => ?_, fun ⟨j, hj, hs⟩ h => hj (disj s j i hs h)⟩
    obtain ⟨j, hj⟩ := cover s
    exact ⟨j, fun e => h (e ▸ hj), hj⟩
  rw [← isOpen_compl_iff, hc]
  exact isOpen_biUnion fun j _ => (W j).isOpen

end HodgeAtoms.Stack
