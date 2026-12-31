module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.localized_rank_locus_chow_decomposition.rank_partition
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift.api

import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A family of fully faithful morphisms with clopen essential images
and exactly one label at every field point gives a cone partition.
Each equivalence to a piece recovers the given morphism on composition. -/
theorem conePartitionOfEssentialImages {S : Scheme.{0}} {X : StackOver S}
    {ι : Type} {M : ι → StackOver S} (f : ∀ i, StackOver.Hom (M i) X)
    (full : ∀ i T, ((f i).left.app T).toFunctor.Full)
    (faithful : ∀ i T, ((f i).left.app T).toFunctor.Faithful)
    (loci : ∀ i (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ W : T.Opens, IsClosed (W : Set T) ∧ ∀ (V : Scheme.{0}) (g : V ⟶ T),
        ((f i).left.app ⟨op V⟩).toFunctor.essImage
          ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔ ∀ v : V, g v ∈ W)
    (field : ∀ (T : Scheme.{0}), IsSpecOfField T →
      ∀ x : X.X.toSchPseudofunctor.obj ⟨op T⟩,
        ∃! i, ((f i).left.app ⟨op T⟩).toFunctor.essImage x) :
    ∃ A : ConePresentationPartition X ι, ∀ i,
      ∃ g : StackOver.Hom (M i) ((A.piece i).toStackOver X),
        g.left.IsFiberwiseEquiv ∧ g.left.vcomp ((A.piece i).inclusionOver X).left = (f i).left := by
  let P (i : ι) : X.X.toSchPseudofunctor.ObjectProperty :=
    ⟨fun U => ((f i).left.app U).toFunctor.essImage⟩
  have ci (i : ι) : (P i).IsClosedUnderIsomorphisms :=
    ⟨fun _ => ⟨by
      rintro _ _ e ⟨x, ⟨a⟩⟩
      exact ⟨x, ⟨a ≪≫ e⟩⟩⟩⟩
  have cm (i : ι) : (P i).IsClosedUnderMapObj := by
    constructor
    intro U V x hx g
    obtain ⟨y, ⟨e⟩⟩ := hx
    refine ⟨((M i).X.toSchPseudofunctor.map g).toFunctor.obj y, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso ((f i).left.naturality g)).app y ≪≫
      (X.X.toSchPseudofunctor.map g).toFunctor.mapIso e
  have h (i : ι) := exists_isStack_isClosedImmersion_of_clopen_loci (P i) (loci i)
  let piece (i : ι) : ClosedSubstack X.X :=
    ⟨P i, ci i, cm i, (h i).choose, (h i).choose_spec.1⟩
  let hOpen : ∀ i, representableOpenImmersion X.X.toSchPseudofunctor
      ((piece i).toStackOver X).X.toSchPseudofunctor ((piece i).inclusionOver X).left :=
    fun i => (h i).choose_spec.2
  have hdisj : Pairwise (fun s t : ι =>
      Disjoint
        (Set.range (points_map_continuous ((piece s).inclusionOver X).left).choose :
          Set (StackPoints X.X))
        (Set.range (points_map_continuous ((piece t).inclusionOver X).left).choose :
          Set (StackPoints X.X))) := by
    intro s t hst
    rw [Set.disjoint_left]
    rintro y ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
    induction w₁ using Quot.ind with
    | mk a =>
      induction w₂ using Quot.ind with
      | mk b =>
        have hpt : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) =
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :=
          (pointsMap_mk ((piece t).inclusionOver X).left b.S b.isSpecOfField b.x).symm.trans
            (hw₂.trans (pointsMap_mk ((piece s).inclusionOver X).left a.S a.isSpecOfField a.x))
        have hmem : (piece s).objects.prop ⟨op b.S⟩ b.x.obj :=
          ClosedSubstack.mem_of_points_eq (piece s) ⟨b.S, b.isSpecOfField, b.x.obj⟩
            ⟨a.S, a.isSpecOfField, a.x.obj⟩ hpt a.x.property
        have hb : (piece t).objects.prop ⟨op b.S⟩ b.x.obj := b.x.property
        exact hst ((field b.S b.isSpecOfField b.x.obj).unique hmem hb)
  have hcov : (⋃ i, (Set.range (points_map_continuous
      ((piece i).inclusionOver X).left).choose : Set (StackPoints X.X))) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    induction y using Quot.ind with
    | mk a =>
      obtain ⟨i, hi, -⟩ := field a.S a.isSpecOfField a.x
      exact ⟨i, Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hi⟩⟩,
        pointsMap_mk ((piece i).inclusionOver X).left a.S a.isSpecOfField ⟨a.x, hi⟩⟩
  refine ⟨⟨piece, hOpen, hdisj, hcov⟩, fun i => ?_⟩
  have mem : ∀ U (x : (M i).X.toSchPseudofunctor.obj U), (P i).prop U
      (((f i).left.app U).toFunctor.obj x) := fun _ x => ⟨x, ⟨Iso.refl _⟩⟩
  let g : StackInGroupoids.Hom (M i).X ((piece i).toStackOver X).X :=
    IntegralSubstack.fullSubstackLift (P i) (h i).choose (f i).left mem
  have hg : g.vcomp ((piece i).inclusionOver X).left = (f i).left :=
    IntegralSubstack.fullSubstackLift_comp_ι (P i) (h i).choose (f i).left mem
  have hover : g.vcomp ((piece i).toStackOver X).toBase = (M i).toBase := by
    have hw : ((piece i).inclusionOver X).left.vcomp X.toBase = ((piece i).toStackOver X).toBase :=
      Over.w ((piece i).inclusionOver X)
    rw [← hw]
    refine (strongTrans_vcomp_assoc g ((piece i).inclusionOver X).left X.toBase).symm.trans ?_
    exact (congrArg (fun a : StackInGroupoids.Hom (M i).X X.X => a.vcomp X.toBase) hg).trans
      (Over.w (f i))
  refine ⟨Over.homMk g hover, (StackInGroupoids.Hom.isFiberwiseEquiv_iff g).mpr ?_, hg⟩
  intro T
  let G : (M i).X.toSchPseudofunctor.obj ⟨op T⟩ ⥤ ((P i).prop ⟨op T⟩).FullSubcategory :=
    (g.app ⟨op T⟩).toFunctor
  let I := ((P i).prop ⟨op T⟩).ι
  have heq := congrArg (fun a : StackInGroupoids.Hom (M i).X X.X => (a.app ⟨op T⟩).toFunctor) hg
  have eq : G ⋙ I = ((f i).left.app ⟨op T⟩).toFunctor := heq
  have : (G ⋙ I).Full := eq.symm ▸ full i _
  have : (G ⋙ I).Faithful := eq.symm ▸ faithful i _
  change G.IsEquivalence
  refine { full := Functor.Full.of_comp_faithful G I
           faithful := Functor.Faithful.of_comp G I
           essSurj := ?_ }
  constructor
  intro y
  obtain ⟨x, ⟨e⟩⟩ := y.property
  exact ⟨x, ⟨I.preimageIso (((eqToIso eq).app x) ≪≫ e)⟩⟩
end HodgeAtoms.Stack
