module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bundle_rank_partition
import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- Every finite family of finite locally free modules on a separated finite-type
Deligne-Mumford stack over a field has a finite clopen rank partition. -/
theorem stackBundleRankPartition_nonempty
    {k : Type u} [Field k] (Y : StackOver (Spec (CommRingCat.of k)))
    (hY : IsSeparatedDMFiniteType Y)
    {ι : Type v} [Finite ι] (F : ι → StackFiniteLocallyFreeModule Y.X) :
    Nonempty (StackBundleRankPartition Y hY F) := by
  classical
  have hlocus : ∀ (T : Scheme.{u}) (M : FiniteLocallyFreeSheaf T) (m : ℕ),
      IsClosed {s : T | M.rank s = m} ∧ IsOpen {s : T | M.rank s = m} := by
    intro T M m
    have h : {s : T | M.rank s = m} = (M.rankLocus m : Set T) := by
      ext s
      exact (M.mem_rankLocus).symm
    rw [h]
    exact ⟨(M.rankLocus m).isClosed, (M.rankLocus m).isOpen⟩
  obtain ⟨-, A, hqc, -⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff Y).mp hY.2.2
  have : CompactSpace A.U := QuasiCompact.compactSpace_of_compactSpace (Y.atlasStr A)
  let a0 : Y.X.toSchPseudofunctor.obj ⟨op A.U⟩ :=
    (A.map.app ⟨op A.U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
  let ρ : A.U → ι → ℕ := fun s i => ((F i).pullback ⟨A.U, a0⟩).rank s
  have hfin : (Set.range ρ).Finite := by
    have hi : ∀ i, (Set.range fun s => ρ s i).Finite := by
      intro i
      have hl : IsLocallyConstant fun s => ρ s i := by
        refine IsLocallyConstant.iff_isOpen_fiber.mpr fun n => ?_
        exact (hlocus A.U ((F i).pullback ⟨A.U, a0⟩) n).2
      exact hl.range_finite
    refine (Set.Finite.pi hi).subset ?_
    rintro _ ⟨s, rfl⟩ i -
    exact ⟨s, rfl⟩
  have := hfin.to_subtype
  let e := Finite.equivFin (Set.range ρ)
  let n : Fin (Nat.card (Set.range ρ)) → ι → ℕ := fun a => (e.symm a).1
  let P : Fin (Nat.card (Set.range ρ)) → Y.X.toSchPseudofunctor.ObjectProperty := fun a =>
    { prop := fun T x => ∀ i (s : T.as.unop), ((F i).pullback ⟨T.as.unop, x⟩).rank s = n a i }
  have hPiso : ∀ a, (P a).IsClosedUnderIsomorphisms := fun a =>
    { isClosedUnderIsomorphisms := fun T => ⟨fun {x y} ee hx i s => by
        let f : (⟨T.as.unop, y⟩ : Y.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T.as.unop, x⟩ :=
          { base := 𝟙 _
            fiber := ee.inv ≫ (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId T)).inv.app x }
        exact (stackFiniteLocallyFree_rank_hom (F i) f s).trans (hx i _)⟩ }
  have hPmap : ∀ a, (P a).IsClosedUnderMapObj := fun a =>
    { map_obj := fun {T S x} hx g i s => by
        let f : (⟨S.as.unop, (Y.X.toSchPseudofunctor.map g).toFunctor.obj x⟩ :
            Y.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T.as.unop, x⟩ :=
          { base := g.as.unop
            fiber := 𝟙 _ }
        exact (stackFiniteLocallyFree_rank_hom (F i) f s).trans (hx i _) }
  have hloci : ∀ a (T : Scheme.{u}) (x : Y.X.toSchPseudofunctor.obj ⟨op T⟩), ∃ W : T.Opens,
      IsClosed (W : Set T) ∧ ∀ (V : Scheme.{u}) (g : V ⟶ T),
        (P a).prop ⟨op V⟩ ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
          ∀ v : V, g v ∈ W := by
    intro a T x
    let W : Set T := ⋂ i, {s | ((F i).pullback ⟨T, x⟩).rank s = n a i}
    have hW : IsOpen W ∧ IsClosed W :=
      ⟨isOpen_iInter_of_finite fun i => (hlocus T ((F i).pullback ⟨T, x⟩) (n a i)).2,
        isClosed_iInter fun i => (hlocus T ((F i).pullback ⟨T, x⟩) (n a i)).1⟩
    refine ⟨⟨W, hW.1⟩, hW.2, fun V g => ?_⟩
    have hr : ∀ i (v : V),
        ((F i).pullback ⟨V, (Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x⟩).rank v =
          ((F i).pullback ⟨T, x⟩).rank (g v) := by
      intro i v
      let f : (⟨V, (Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x⟩ :
          Y.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, x⟩ :=
        { base := g
          fiber := 𝟙 _ }
      exact stackFiniteLocallyFree_rank_hom (F i) f v
    constructor
    · intro h v
      exact Set.mem_iInter.mpr fun i => (hr i v).symm.trans (h i v)
    · intro h i v
      exact (hr i v).trans (Set.mem_iInter.mp (h v) i)
  have hbuild : ∀ a, ∃ Z : ClosedSubstack Y.X, Z.objects = P a ∧
      representableOpenImmersion Y.X.toSchPseudofunctor
        (Z.toStackOver Y).X.toSchPseudofunctor (Z.inclusionOver Y).left := by
    intro a
    have := hPiso a
    have := hPmap a
    obtain ⟨hs, hc, ho⟩ := exists_isStack_isClosedImmersion_of_clopen_loci (P a) (hloci a)
    exact ⟨⟨P a, hPiso a, hPmap a, hs, hc⟩, rfl, ho⟩
  choose Z hZ hZo using hbuild
  have hgood := fun a => chowLocalizationClosedGood Y (Z a) hY
  have memP : ∀ a (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x), (Z a).objects.prop T x ↔
      ∀ i (s : T.as.unop), ((F i).pullback ⟨T.as.unop, x⟩).rank s = n a i := by
    intro a T x
    rw [hZ a]
  refine ⟨{
    size := Nat.card (Set.range ρ)
    partition := { piece := Z, isOpen := hZo, disjoint := ?_, covers := ?_ }
    good := hgood
    proper := fun a => closedSubstack_inclusionOver_isProper hY (Z a) (hgood a)
    flat := fun a => (representableOpenImmersion_flat_pure_zero _ (hZo a)).1
    relDim := fun a => (representableOpenImmersion_flat_pure_zero _ (hZo a)).2
    rank := fun i a => n a i
    hasRank := fun i a x t =>
      (congrArg (fun M : FiniteLocallyFreeSheaf x.base => M.rank t)
        (stackFiniteLocallyFree_pullback_pullback ((Z a).inclusionOver Y).left (F i) x)).trans
          ((memP a _ _).mp x.fiber.property i t) }⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro y ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
    induction w₁ using Quot.ind with
    | mk c =>
      induction w₂ using Quot.ind with
      | mk d =>
        have hpt : (Quot.mk _ ⟨d.S, d.isSpecOfField, d.x.obj⟩ :
              dmFiniteTypeProperStacks.points Y.X) =
            Quot.mk _ ⟨c.S, c.isSpecOfField, c.x.obj⟩ :=
          (pointsMap_mk ((Z b).inclusionOver Y).left d.S d.isSpecOfField d.x).symm.trans
            (hw₂.trans (pointsMap_mk ((Z a).inclusionOver Y).left c.S c.isSpecOfField c.x))
        have hmem : (Z a).objects.prop ⟨op d.S⟩ d.x.obj :=
          ClosedSubstack.mem_of_points_eq (Z a) ⟨d.S, d.isSpecOfField, d.x.obj⟩
            ⟨c.S, c.isSpecOfField, c.x.obj⟩ hpt c.x.property
        obtain ⟨L, hL, ⟨j⟩⟩ := d.isSpecOfField
        let _ := hL.toField
        have j' : Spec (.of L) ≅ d.S := j.symm
        obtain ⟨p⟩ : Nonempty (Spec (.of L)) := inferInstance
        apply hab
        have hn : n a = n b := funext fun i =>
          ((memP a _ _).mp hmem i (j'.hom p)).symm.trans
            ((memP b _ _).mp d.x.property i (j'.hom p))
        exact e.symm.injective (Subtype.ext hn)
  · refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    obtain ⟨s, hs⟩ := smoothAtlas_pointOfScheme_surjective Y.X A y
    have hy : y = (Quot.mk _ (⟨Spec (A.U.residueField s),
        ⟨A.U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Y.X.toSchPseudofunctor.map (A.U.fromSpecResidueField s).op.toLoc).toFunctor.obj a0⟩ :
          StackFieldPoint Y.X.toSchPseudofunctor) : StackPoints Y.X) := by
      rw [← hs]
      exact (dmFiniteTypeProperStacks_pointOfScheme A.map s).trans
        ((StackPoints.ofScheme_eq_ofObj A.map s).trans (StackPoints.ofObj_eq_quot_mk a0 s))
    let a := e ⟨ρ s, s, rfl⟩
    have hna : n a = ρ s := by
      show (e.symm (e _)).1 = ρ s
      rw [e.symm_apply_apply]
    have hmem : (Z a).objects.prop ⟨op (Spec (A.U.residueField s))⟩
        ((Y.X.toSchPseudofunctor.map (A.U.fromSpecResidueField s).op.toLoc).toFunctor.obj a0) := by
      obtain ⟨W, -, hW⟩ := hloci a A.U a0
      have h1 : (P a).prop ⟨op A.U⟩ a0 → True := fun _ => trivial
      rw [hZ a]
      intro i v
      let f : (⟨Spec (A.U.residueField s),
          (Y.X.toSchPseudofunctor.map (A.U.fromSpecResidueField s).op.toLoc).toFunctor.obj a0⟩ :
          Y.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨A.U, a0⟩ :=
        { base := A.U.fromSpecResidueField s
          fiber := 𝟙 _ }
      refine (stackFiniteLocallyFree_rank_hom (F i) f v).trans ?_
      rw [show f.base v = s from A.U.fromSpecResidueField_apply s v]
      exact (congrFun hna i).symm
    refine ⟨a, ?_⟩
    rw [hy]
    exact ⟨Quot.mk _ ⟨Spec (A.U.residueField s),
      ⟨A.U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, ⟨_, hmem⟩⟩,
      pointsMap_mk ((Z a).inclusionOver Y).left _ _ _⟩

/-- Two clopen rank partitions of a finite family have a common refinement, whose inclusions
factor on the nose through pieces of both. -/
theorem stackBundleRankPartition_common_refinement
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    {hY : IsSeparatedDMFiniteType Y}
    {ι : Type v} {F : ι → StackFiniteLocallyFreeModule Y.X}
    (P Q : StackBundleRankPartition Y hY F) :
    ∃ (T : StackBundleRankPartition Y hY F) (σ : Fin T.size → Fin P.size)
      (τ : Fin T.size → Fin Q.size),
      (∀ t, ∃ f : StackOver.Hom ((T.partition.piece t).toStackOver Y)
          ((P.partition.piece (σ t)).toStackOver Y),
        CategoryStruct.comp (obj := StackInGroupoids.{u}) f.left
            ((P.partition.piece (σ t)).inclusionOver Y).left =
          ((T.partition.piece t).inclusionOver Y).left) ∧
      (∀ t, ∃ f : StackOver.Hom ((T.partition.piece t).toStackOver Y)
          ((Q.partition.piece (τ t)).toStackOver Y),
        CategoryStruct.comp (obj := StackInGroupoids.{u}) f.left
            ((Q.partition.piece (τ t)).inclusionOver Y).left =
          ((T.partition.piece t).inclusionOver Y).left) := by
  classical
  let σ : Fin (P.size * Q.size) → Fin P.size := fun t => (finProdFinEquiv.symm t).1
  let τ : Fin (P.size * Q.size) → Fin Q.size := fun t => (finProdFinEquiv.symm t).2
  let R : Fin (P.size * Q.size) → Y.X.toSchPseudofunctor.ObjectProperty := fun t =>
    { prop := fun T x => (P.partition.piece (σ t)).objects.prop T x ∧
        (Q.partition.piece (τ t)).objects.prop T x }
  have hRiso : ∀ t, (R t).IsClosedUnderIsomorphisms := fun t =>
    { isClosedUnderIsomorphisms := fun T => ⟨fun {x y} ee hx => by
        have h1 := (P.partition.piece (σ t)).isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
        have h2 := (Q.partition.piece (τ t)).isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
        exact ⟨h1.of_iso ee hx.1, h2.of_iso ee hx.2⟩⟩ }
  have hRmap : ∀ t, (R t).IsClosedUnderMapObj := fun t =>
    { map_obj := fun {T S x} hx g => by
        have h1 := (P.partition.piece (σ t)).isClosedUnderMapObj
        have h2 := (Q.partition.piece (τ t)).isClosedUnderMapObj
        exact ⟨(P.partition.piece (σ t)).objects.map_obj hx.1 g,
          (Q.partition.piece (τ t)).objects.map_obj hx.2 g⟩ }
  have hbuild : ∀ t, ∃ Z : ClosedSubstack Y.X, Z.objects = R t ∧
      representableOpenImmersion Y.X.toSchPseudofunctor
        (Z.toStackOver Y).X.toSchPseudofunctor (Z.inclusionOver Y).left := by
    intro t
    have := hRiso t
    have := hRmap t
    have hloci : ∀ (T : Scheme.{u}) (x : Y.X.toSchPseudofunctor.obj ⟨op T⟩), ∃ W : T.Opens,
        IsClosed (W : Set T) ∧ ∀ (V : Scheme.{u}) (g : V ⟶ T),
          (R t).prop ⟨op V⟩ ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
            ∀ v : V, g v ∈ W := by
      intro T x
      obtain ⟨W₁, c₁, h₁⟩ := P.partition.exists_clopen_mem_iff (σ t) T x
      obtain ⟨W₂, c₂, h₂⟩ := Q.partition.exists_clopen_mem_iff (τ t) T x
      refine ⟨W₁ ⊓ W₂, c₁.inter c₂, fun V g => ?_⟩
      exact (and_congr (h₁ V g) (h₂ V g)).trans forall_and.symm
    obtain ⟨hs, hc, ho⟩ := exists_isStack_isClosedImmersion_of_clopen_loci (R t) hloci
    exact ⟨⟨R t, hRiso t, hRmap t, hs, hc⟩, rfl, ho⟩
  choose Z hZ hZo using hbuild
  have hgood := fun t => chowLocalizationClosedGood Y (Z t) hY
  have memR : ∀ t (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x), (Z t).objects.prop T x ↔
      (P.partition.piece (σ t)).objects.prop T x ∧
        (Q.partition.piece (τ t)).objects.prop T x := by
    intro t T x
    rw [hZ t]
  have mapP : ∀ t, ∃ f : StackOver.Hom ((Z t).toStackOver Y)
        ((P.partition.piece (σ t)).toStackOver Y),
      CategoryStruct.comp (obj := StackInGroupoids.{u}) f.left
          ((P.partition.piece (σ t)).inclusionOver Y).left = ((Z t).inclusionOver Y).left := by
    intro t
    have := (Z t).isClosedUnderMapObj
    have h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (Z t).toStack.toSchPseudofunctor.obj T),
        (P.partition.piece (σ t)).objects.prop T
          ((((Z t).inclusionOver Y).left.app T).toFunctor.obj w) :=
      fun T w => ((memR t T w.obj).mp w.property).1
    have e := ClosedSubstack.lift_comp_inclusion (P.partition.piece (σ t))
      ((Z t).inclusionOver Y).left h
    refine ⟨CategoryTheory.Over.homMk
      ((P.partition.piece (σ t)).lift ((Z t).inclusionOver Y).left h) ?_, e⟩
    exact congrArg (fun q => CategoryStruct.comp (obj := StackInGroupoids.{u}) q Y.toBase) e
  have mapQ : ∀ t, ∃ f : StackOver.Hom ((Z t).toStackOver Y)
        ((Q.partition.piece (τ t)).toStackOver Y),
      CategoryStruct.comp (obj := StackInGroupoids.{u}) f.left
          ((Q.partition.piece (τ t)).inclusionOver Y).left = ((Z t).inclusionOver Y).left := by
    intro t
    have := (Z t).isClosedUnderMapObj
    have h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (Z t).toStack.toSchPseudofunctor.obj T),
        (Q.partition.piece (τ t)).objects.prop T
          ((((Z t).inclusionOver Y).left.app T).toFunctor.obj w) :=
      fun T w => ((memR t T w.obj).mp w.property).2
    have e := ClosedSubstack.lift_comp_inclusion (Q.partition.piece (τ t))
      ((Z t).inclusionOver Y).left h
    refine ⟨CategoryTheory.Over.homMk
      ((Q.partition.piece (τ t)).lift ((Z t).inclusionOver Y).left h) ?_, e⟩
    exact congrArg (fun q => CategoryStruct.comp (obj := StackInGroupoids.{u}) q Y.toBase) e
  refine ⟨{
    size := P.size * Q.size
    partition := { piece := Z, isOpen := hZo, disjoint := ?_, covers := ?_ }
    good := hgood
    proper := fun t => closedSubstack_inclusionOver_isProper hY (Z t) (hgood t)
    flat := fun t => (representableOpenImmersion_flat_pure_zero _ (hZo t)).1
    relDim := fun t => (representableOpenImmersion_flat_pure_zero _ (hZo t)).2
    rank := fun i t => P.rank i (σ t)
    hasRank := fun i t x s => by
      have hx := ((memR t _ _).mp x.fiber.property).1
      exact (congrArg (fun M : FiniteLocallyFreeSheaf x.base => M.rank s)
        (stackFiniteLocallyFree_pullback_pullback ((Z t).inclusionOver Y).left (F i) x)).trans
          ((congrArg (fun M : FiniteLocallyFreeSheaf x.base => M.rank s)
            (stackFiniteLocallyFree_pullback_pullback
              ((P.partition.piece (σ t)).inclusionOver Y).left (F i)
              ⟨x.base, ⟨x.fiber.obj, hx⟩⟩)).symm.trans
            (P.hasRank i (σ t) ⟨x.base, ⟨x.fiber.obj, hx⟩⟩ s)) }, σ, τ, mapP, mapQ⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro y ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
    induction w₁ using Quot.ind with
    | mk c =>
      induction w₂ using Quot.ind with
      | mk d =>
        have hpt : (Quot.mk _ ⟨d.S, d.isSpecOfField, d.x.obj⟩ :
              dmFiniteTypeProperStacks.points Y.X) =
            Quot.mk _ ⟨c.S, c.isSpecOfField, c.x.obj⟩ :=
          (pointsMap_mk ((Z b).inclusionOver Y).left d.S d.isSpecOfField d.x).symm.trans
            (hw₂.trans (pointsMap_mk ((Z a).inclusionOver Y).left c.S c.isSpecOfField c.x))
        have hc := (memR a _ _).mp c.x.property
        have hd := (memR b _ _).mp d.x.property
        have hdP : (P.partition.piece (σ a)).objects.prop ⟨op d.S⟩ d.x.obj :=
          ClosedSubstack.mem_of_points_eq _ ⟨d.S, d.isSpecOfField, d.x.obj⟩
            ⟨c.S, c.isSpecOfField, c.x.obj⟩ hpt hc.1
        have hdQ : (Q.partition.piece (τ a)).objects.prop ⟨op d.S⟩ d.x.obj :=
          ClosedSubstack.mem_of_points_eq _ ⟨d.S, d.isSpecOfField, d.x.obj⟩
            ⟨c.S, c.isSpecOfField, c.x.obj⟩ hpt hc.2
        have hP : σ a = σ b := by
          by_contra h
          exact Set.disjoint_left.mp (P.partition.disjoint h)
            (⟨Quot.mk _ ⟨d.S, d.isSpecOfField, ⟨d.x.obj, hdP⟩⟩,
              pointsMap_mk ((P.partition.piece (σ a)).inclusionOver Y).left d.S d.isSpecOfField _⟩)
            (⟨Quot.mk _ ⟨d.S, d.isSpecOfField, ⟨d.x.obj, hd.1⟩⟩,
              pointsMap_mk ((P.partition.piece (σ b)).inclusionOver Y).left d.S d.isSpecOfField _⟩)
        have hQ : τ a = τ b := by
          by_contra h
          exact Set.disjoint_left.mp (Q.partition.disjoint h)
            (⟨Quot.mk _ ⟨d.S, d.isSpecOfField, ⟨d.x.obj, hdQ⟩⟩,
              pointsMap_mk ((Q.partition.piece (τ a)).inclusionOver Y).left d.S d.isSpecOfField _⟩)
            (⟨Quot.mk _ ⟨d.S, d.isSpecOfField, ⟨d.x.obj, hd.2⟩⟩,
              pointsMap_mk ((Q.partition.piece (τ b)).inclusionOver Y).left d.S d.isSpecOfField _⟩)
        exact hab (finProdFinEquiv.symm.injective (Prod.ext hP hQ))
  · refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    have hP := Set.eq_univ_iff_forall.mp P.partition.covers y
    have hQ := Set.eq_univ_iff_forall.mp Q.partition.covers y
    obtain ⟨a, z, hz⟩ := Set.mem_iUnion.mp hP
    obtain ⟨b, w, hw⟩ := Set.mem_iUnion.mp hQ
    induction z using Quot.ind with
    | mk c =>
      induction w using Quot.ind with
      | mk d =>
        have hzy : y = (Quot.mk _ ⟨c.S, c.isSpecOfField, c.x.obj⟩ :
            dmFiniteTypeProperStacks.points Y.X) :=
          hz.symm.trans (pointsMap_mk ((P.partition.piece a).inclusionOver Y).left c.S
            c.isSpecOfField c.x)
        have hwy : y = (Quot.mk _ ⟨d.S, d.isSpecOfField, d.x.obj⟩ :
            dmFiniteTypeProperStacks.points Y.X) :=
          hw.symm.trans (pointsMap_mk ((Q.partition.piece b).inclusionOver Y).left d.S
            d.isSpecOfField d.x)
        have hcQ : (Q.partition.piece b).objects.prop ⟨op c.S⟩ c.x.obj :=
          ClosedSubstack.mem_of_points_eq _ ⟨c.S, c.isSpecOfField, c.x.obj⟩
            ⟨d.S, d.isSpecOfField, d.x.obj⟩ (hzy.symm.trans hwy) d.x.property
        let t := finProdFinEquiv (a, b)
        have ht : finProdFinEquiv.symm t = (a, b) := finProdFinEquiv.symm_apply_apply _
        have hσ : σ t = a := congrArg Prod.fst ht
        have hτ : τ t = b := congrArg Prod.snd ht
        have hmem : (Z t).objects.prop ⟨op c.S⟩ c.x.obj := by
          refine (memR t _ _).mpr ?_
          rw [hσ, hτ]
          exact ⟨c.x.property, hcQ⟩
        refine ⟨t, ?_⟩
        rw [hzy]
        exact ⟨Quot.mk _ ⟨c.S, c.isSpecOfField, ⟨c.x.obj, hmem⟩⟩,
          pointsMap_mk ((Z t).inclusionOver Y).left _ _ _⟩

end HodgeAtoms.Stack
