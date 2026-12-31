module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.space_rep_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a representable open immersion of stacks and an object `x` over a test scheme `T`,
there is an open subscheme `W` of `T` such that pullbacks of `x` lie in the essential image
of the immersion exactly over `W`. -/
theorem exists_opens_essImage_iff {Z Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Z Y)
    (hf : representableOpenImmersion Y.toSchPseudofunctor Z.toSchPseudofunctor f)
    (T : Scheme.{u}) (x : Y.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ W : T.Opens, ∀ (V : Scheme.{u}) (g : V ⟶ T),
      (∃ a, Nonempty ((f.app ⟨op V⟩).toFunctor.obj a ≅
        (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) ↔ ∀ v : V, g v ∈ W := by
  let P : Y.toSchPseudofunctor.ObjectProperty :=
    { prop := fun U y => ∃ a : Z.toSchPseudofunctor.obj U,
        Nonempty ((f.app U).toFunctor.obj a ≅ y) }
  have hIso : P.IsClosedUnderIsomorphisms :=
    { isClosedUnderIsomorphisms := fun _ => ⟨fun e h => by
        obtain ⟨a, ⟨e₁⟩⟩ := h
        exact ⟨a, ⟨e₁ ≪≫ e⟩⟩⟩ }
  have hMap : P.IsClosedUnderMapObj :=
    { map_obj := fun {_X _Y} {_x} hM g => by
        obtain ⟨a, ⟨e₁⟩⟩ := hM
        refine ⟨((Z.toSchPseudofunctor.map g).toFunctor).obj a, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (f.naturality g)).app a ≪≫
          ((Y.toSchPseudofunctor.map g).toFunctor).mapIso e₁ }
  haveI : P.IsClosedUnderIsomorphisms := hIso
  haveI : P.IsClosedUnderMapObj := hMap
  haveI : ∀ U, (P.prop U).IsClosedUnderIsomorphisms := hIso.isClosedUnderIsomorphisms
  let t : StackInGroupoids.Hom (schemeStack T) Y := pointTrans Y.toSchPseudofunctor T x
  have ht : ∀ (V : Scheme.{u}) (g : V ⟶ T),
      Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅
        (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) := fun _ _ => ⟨Iso.refl _⟩
  obtain ⟨_, _, hrep⟩ := (representableOpenImmersion_iff f).mp hf
  obtain ⟨R, U, e, hj⟩ := hrep T t
  let j : U ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
  have : IsOpenImmersion j := hj
  have hjmap : yoneda.map j = e.inv ≫ R.toBase := yoneda.map_preimage _
  refine ⟨j.opensRange, fun V g => ⟨fun hg v => ?_, fun hg => ?_⟩⟩
  · let i : Spec (V.residueField v) ⟶ V := V.fromSpecResidueField v
    obtain ⟨e₁⟩ := ht (Spec (V.residueField v)) (i ≫ g)
    have h₁ : P.prop ⟨op (Spec (V.residueField v))⟩
        ((Y.toSchPseudofunctor.map (i ≫ g).op.toLoc).toFunctor.obj x) := by
      have h₂ := P.map_obj (f := i.op.toLoc) hg
      exact (P.prop ⟨op (Spec (V.residueField v))⟩).prop_of_iso
        ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp g.op.toLoc i.op.toLoc)).app x).symm h₂
    have h₃ : P.prop ⟨op (Spec (V.residueField v))⟩
        ((t.app ⟨op (Spec (V.residueField v))⟩).toFunctor.obj ⟨⟨i ≫ g⟩⟩) :=
      (P.prop ⟨op (Spec (V.residueField v))⟩).prop_of_iso e₁.symm h₁
    obtain ⟨a, ⟨e₂⟩⟩ := h₃
    let c : CategoricalPullback (f.app ⟨op (Spec (V.residueField v))⟩).toFunctor
        (t.app ⟨op (Spec (V.residueField v))⟩).toFunctor :=
      { fst := a
        snd := ⟨⟨i ≫ g⟩⟩
        iso := e₂ }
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
    exact ⟨c.fst, ⟨c.iso ≪≫ (t.app ⟨op V⟩).toFunctor.mapIso (eqToIso hsnd) ≪≫ e₁⟩⟩

end HodgeAtoms.Stack
