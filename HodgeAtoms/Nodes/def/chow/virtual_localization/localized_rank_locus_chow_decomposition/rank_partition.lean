module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.algebra
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
public import HodgeAtoms.Nodes.«def».stack_layer.stack_field_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public import Mathlib.Topology.LocallyConstant.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- Objects of the first stack in the mixed quotient cut out by the rank of `M` equal to `s`. -/
private noncomputable def rankObjectProperty {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X) (s : ℕ) :
    X.X.toSchPseudofunctor.ObjectProperty where
  prop := fun U x => ∀ t : U.as.unop, (M.pullback ⟨U.as.unop, x⟩).rank t = s

private lemma rankPred_iso {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X) (s : ℕ)
    {U : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {x x' : X.X.toSchPseudofunctor.obj U} (e : x ≅ x') :
    (rankObjectProperty M s).prop U x → (rankObjectProperty M s).prop U x' := by
  intro h t
  let φ : (⟨U.as.unop, x⟩ :
      Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor) ⟶ ⟨U.as.unop, x'⟩ :=
    ⟨𝟙 U.as.unop, e.hom ≫
      ((X.X.toSchPseudofunctor.mapId U).inv.toNatTrans.app x')⟩
  have hφ := stackFiniteLocallyFree_rank_hom M φ t
  exact hφ.symm.trans (h t)

private lemma rankPred_pull {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X) (s : ℕ)
    {U V : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : U ⟶ V)
    {x : X.X.toSchPseudofunctor.obj U}
    (hx : (rankObjectProperty M s).prop U x) :
    (rankObjectProperty M s).prop V ((X.X.toSchPseudofunctor.map f).toFunctor.obj x) := by
  intro t
  let φ := Pseudofunctor.CoGrothendieck.cartesianLift
    (F := X.X.toSchPseudofunctor) x f.as.unop
  have hφ := stackFiniteLocallyFree_rank_hom M φ t
  exact hφ.trans (hx (φ.base t))

private lemma rankPred_key {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X)
    {V T : Scheme.{u}} (g : V ⟶ T)
    (x : X.X.toSchPseudofunctor.obj ⟨op T⟩) (v : ↥V) :
    (M.pullback ⟨V, (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x⟩).rank v =
      (M.pullback ⟨T, x⟩).rank (g v) :=
  stackFiniteLocallyFree_rank_hom M
    (Pseudofunctor.CoGrothendieck.cartesianLift
      (F := X.X.toSchPseudofunctor) x g) v

private instance rankObjectProperty_isClosedUnderIsomorphisms
    {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X) (s : ℕ) :
    (rankObjectProperty M s).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms _ := ⟨fun e h => rankPred_iso M s e h⟩

private instance rankObjectProperty_isClosedUnderMapObj
    {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X) (s : ℕ) :
    (rankObjectProperty M s).IsClosedUnderMapObj where
  map_obj {_X _Y} {_x} hM f := rankPred_pull M s f hM

private lemma rankPred_loci {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X) (s : ℕ)
    (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ W : T.Opens, IsClosed (W : Set T) ∧ ∀ (V : Scheme.{u}) (g : V ⟶ T),
      (rankObjectProperty M s).prop ⟨op V⟩
          ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
        ∀ v : V, g v ∈ W := by
  have hclopen : IsClopen {t : ↥T | (M.pullback ⟨T, x⟩).rank t = s} :=
    ((M.pullback ⟨T, x⟩).rank.isLocallyConstant).isClopen_fiber s
  refine ⟨⟨{t : ↥T | (M.pullback ⟨T, x⟩).rank t = s}, hclopen.isOpen⟩, hclopen.isClosed,
    fun V g => ⟨fun h v => (rankPred_key M g x v).symm.trans (h v),
      fun h v => (rankPred_key M g x v).trans (h v)⟩⟩

/-- The objects of a stack where a finite locally free module has constant rank `s` form an open
and closed substack. -/
private noncomputable def rankSubstack {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X) (s : ℕ) : ClosedSubstack X.X :=
  have hP := exists_isStack_isClosedImmersion_of_clopen_loci
    (rankObjectProperty M s) (rankPred_loci M s)
  ⟨rankObjectProperty M s, inferInstance, inferInstance, hP.choose, hP.choose_spec.1⟩

private lemma rankSubstack_isOpen {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X) (s : ℕ) :
    representableOpenImmersion X.X.toSchPseudofunctor
      ((rankSubstack M s).toStackOver X).X.toSchPseudofunctor
      ((rankSubstack M s).inclusionOver X).left :=
  (exists_isStack_isClosedImmersion_of_clopen_loci
    (rankObjectProperty M s) (rankPred_loci M s)).choose_spec.2

/-- Given a finite set of natural numbers containing the rank of a finite locally free module `M`
at every point of every test object of a stack `X`, the stack is partitioned into open and closed
substacks on which `M` has constant rank `s`. -/
theorem exists_rank_partition {X : StackOver (Spec (CommRingCat.of k))}
    (M : StackFiniteLocallyFreeModule X.X) (A : Finset ℕ)
    (hA : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (M.pullback x).rank t ∈ A) :
    ∃ part : ConePresentationPartition X A, ∀ (s : A) (T : Scheme.{u})
      (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (part.piece s).objects.prop ⟨op T⟩ x ↔
        ∀ t : T, (M.pullback ⟨T, x⟩).rank t = s := by
  classical
  let piece : A → ClosedSubstack X.X := fun s => rankSubstack M s
  let hOpen : ∀ s : A, representableOpenImmersion X.X.toSchPseudofunctor
      ((piece s).toStackOver X).X.toSchPseudofunctor ((piece s).inclusionOver X).left :=
    fun s => rankSubstack_isOpen M s
  have hdisj : Pairwise (fun s t : A =>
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
        obtain ⟨v⟩ := (isSpecOfField_subsingleton b.isSpecOfField).2
        exact hst (Subtype.ext ((hmem v).symm.trans (hb v)))
  have hcov : (⋃ s : A, (Set.range (points_map_continuous
      ((piece s).inclusionOver X).left).choose : Set (StackPoints X.X))) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    induction y using Quot.ind with
    | mk a =>
      obtain ⟨v⟩ := (isSpecOfField_subsingleton a.isSpecOfField).2
      let s0 : ℕ := (M.pullback ⟨a.S, a.x⟩).rank v
      have hs0 : s0 ∈ A := hA ⟨a.S, a.x⟩ v
      have hsub := isSpecOfField_subsingleton a.isSpecOfField
      let prop : (rankObjectProperty M s0).prop ⟨op a.S⟩ a.x := by
        intro t
        have hvt : t = v := hsub.1.elim t v
        rw [hvt]
      refine ⟨⟨s0, hs0⟩, Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, prop⟩⟩, ?_⟩
      exact pointsMap_mk ((piece ⟨s0, hs0⟩).inclusionOver X).left a.S a.isSpecOfField
        ⟨a.x, prop⟩
  refine ⟨{ piece := piece, isOpen := hOpen, disjoint := hdisj, covers := hcov },
    fun s T x => ?_⟩
  rfl

end HodgeAtoms.Stack
