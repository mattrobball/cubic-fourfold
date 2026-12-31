module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The continuous map on stack points chosen by `points_map_continuous φ` sends the point
represented by a field-valued object `(S, x)` to the point represented by `(S, φ(x))`. -/
theorem points_map_continuous_choose_mk {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (a : StackFieldPoint X.toSchPseudofunctor) :
    (points_map_continuous φ).choose (StackPoints.mk a) =
      StackPoints.mk ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ := by
  let f : StackPoints X → StackPoints Y :=
    StackPoints.map (fun b =>
      ⟨b.S, b.isSpecOfField, (φ.app ⟨op b.S⟩).toFunctor.obj b.x⟩) (by
      intro b₁ b₂ h
      rw [StackPoints.rel_iff] at h ⊢
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := h
      refine ⟨L, hL, i, j, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).symm.app b₁.x ≪≫
        (φ.app ⟨op L⟩).toFunctor.mapIso e ≪≫
        (Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app b₂.x)
  have hcomp : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      f (StackPoints.ofScheme t s) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t φ) s := by
    intro T t s
    refine StackPoints.sound (StackPoints.rel_iff.mpr
      ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩)
    exact (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso (φ.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).symm.app _
  have hfCont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) f := by
    change @Continuous _ _ (StackPoints.instTopologicalSpace X)
      (StackPoints.instTopologicalSpace Y) f
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
    rw [continuous_coinduced_dom]
    have hfun : f ∘ StackPoints.ofScheme p =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p φ) :=
      funext (hcomp U p)
    rw [hfun]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp p φ) continuous_coinduced_rng)
  obtain ⟨g₀, _hg₀, huniq⟩ := points_map_continuous_existsUnique φ
  have h1 : (points_map_continuous φ).choose = g₀ :=
    huniq _ (points_map_continuous φ).choose_spec
  have h2 : f = g₀ := huniq f ⟨hfCont, hcomp⟩
  rw [h1, ← h2]
  exact StackPoints.map_mk _ _ a

/-- The point-space image of the scheme-theoretic inverse image of a closed substack `W` along `g`
equals the preimage under the point-space map of `g` of the point-space image of `W`. -/
theorem closedSubstack_inverseImage_points_range {B : Scheme.{u}}
    {M M' : StackOver B} (g : StackOver.Hom M' M) (W : ClosedSubstack M.X) :
    (Set.range (points_map_continuous ((W.inverseImage g.left).inclusionOver M').left).choose :
        Set (StackPoints M'.X)) =
      (points_map_continuous g.left).choose ⁻¹'
        (Set.range (points_map_continuous (W.inclusionOver M).left).choose :
          Set (StackPoints M.X)) := by
  have hEqvRel : ∀ {Z : StackInGroupoids.{u}} {a b : StackFieldPoint Z.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel a b → StackPoints.Rel a b := by
    intro Z a b h
    induction h with
    | rel _ _ hrel => exact hrel
    | refl x =>
      exact StackPoints.rel_iff.mpr ⟨x.S, x.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    | symm _ _ _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
      exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      exact StackPoints.rel_iff.mpr
        (StackPoints.rel_trans (StackPoints.rel_iff.mp ih1) (StackPoints.rel_iff.mp ih2))
  ext p
  induction p using StackPoints.ind with
  | _ a =>
    rcases a with ⟨S, hS, y⟩
    constructor
    · rintro ⟨q, hq⟩
      induction q using StackPoints.ind with
      | _ b =>
        rcases b with ⟨T, hT, x⟩
        rw [points_map_continuous_choose_mk] at hq
        change StackPoints.mk ⟨T, hT, x.obj⟩ = StackPoints.mk ⟨S, hS, y⟩ at hq
        have hgEq : (points_map_continuous g.left).choose (StackPoints.mk ⟨S, hS, y⟩) =
            StackPoints.mk ⟨T, hT, (g.left.app ⟨op T⟩).toFunctor.obj x.obj⟩ :=
          (congrArg (points_map_continuous g.left).choose hq.symm).trans
            (points_map_continuous_choose_mk g.left ⟨T, hT, x.obj⟩)
        have hx' : W.objects.prop ⟨op T⟩ ((g.left.app ⟨op T⟩).toFunctor.obj x.obj) :=
          (W.mem_inverseImage_iff g.left ⟨op T⟩ x.obj).mp x.property
        refine ⟨StackPoints.mk ⟨T, hT, ⟨(g.left.app ⟨op T⟩).toFunctor.obj x.obj, hx'⟩⟩, ?_⟩
        exact (points_map_continuous_choose_mk (W.inclusionOver M).left
          ⟨T, hT, ⟨(g.left.app ⟨op T⟩).toFunctor.obj x.obj, hx'⟩⟩).trans hgEq.symm
    · rintro ⟨q, hq⟩
      induction q using StackPoints.ind with
      | _ b =>
        rcases b with ⟨T, hT, x⟩
        change (points_map_continuous (W.inclusionOver M).left).choose (StackPoints.mk ⟨T, hT, x⟩) =
          (points_map_continuous g.left).choose (StackPoints.mk ⟨S, hS, y⟩) at hq
        rw [points_map_continuous_choose_mk, points_map_continuous_choose_mk] at hq
        change StackPoints.mk ⟨T, hT, x.obj⟩ =
          StackPoints.mk ⟨S, hS, (g.left.app ⟨op S⟩).toFunctor.obj y⟩ at hq
        have hrel := hEqvRel (StackPoints.mk_eq_mk.mp hq)
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp hrel
        have hi : W.objects.prop ⟨op L⟩
            ((M.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x.obj) :=
          W.isClosedUnderMapObj.map_obj x.property i.op.toLoc
        have e' : (M.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x.obj ≅
            (g.left.app ⟨op L⟩).toFunctor.obj
              ((M'.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y) :=
          e ≪≫ (Cat.Hom.toNatIso (g.left.naturality j.op.toLoc)).symm.app y
        have hj : W.objects.prop ⟨op L⟩
            ((g.left.app ⟨op L⟩).toFunctor.obj
              ((M'.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y)) :=
          (W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op L⟩).of_iso e' hi
        have hjInv : (W.inverseImage g.left).objects.prop ⟨op L⟩
            ((M'.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y) :=
          (W.mem_inverseImage_iff g.left ⟨op L⟩ _).mpr hj
        refine ⟨StackPoints.mk
          ⟨L, hL, ⟨(M'.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y, hjInv⟩⟩, ?_⟩
        rw [points_map_continuous_choose_mk]
        change StackPoints.mk ⟨L, hL, (M'.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y⟩ =
          StackPoints.mk ⟨S, hS, y⟩
        exact StackPoints.mk_eq_of_pullback_iso hL hS hL (𝟙 L) j
          ((Cat.Hom.toNatIso (M'.X.toSchPseudofunctor.mapId ⟨op L⟩)).app _)

/-- Pulling back a clopen partition of `M` along a morphism `g : M' → M` of stacks over a field
gives a clopen partition of `M'` whose pieces are the scheme-theoretic inverse images of the
pieces of `M`, each fibrewise equivalent over `M'` to the corresponding 2-fibre product piece;
furthermore, whenever the 2-fibre product piece is separated Deligne–Mumford of finite type,
so is the inverse-image piece and the equivalence is proper, flat, and of pure relative
dimension `0`. -/
@[blueprint "forgetting_inverse_partition"]
theorem forgettingInversePartition {K : Type u} [Field K]
    {M M' : StackOver (Spec (CommRingCat.of K))}
    (g : StackOver.Hom M' M) {ι : Type v}
    (partition : ConePresentationPartition M ι) :
    ∃ (A : ConePresentationPartition M' ι)
      (s : ∀ t : ι, StackOver.Hom ((A.piece t).toStackOver M')
        (StackOver.twoFibreProduct ((partition.piece t).inclusionOver M) g)),
      (∀ t : ι, A.piece t = (partition.piece t).inverseImage g.left) ∧
      (∀ t : ι, (s t).left.IsFiberwiseEquiv ∧
        Nonempty (@Iso (((A.piece t).toStackOver M').X.toSchPseudofunctor ⟶
          M'.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
          ((s t).left ≫ (StackOver.twoFibreProductSnd ((partition.piece t).inclusionOver M) g).left)
          ((A.piece t).inclusionOver M').left) ∧
        (∀ hPiece' : IsSeparatedDMFiniteType
            (StackOver.twoFibreProduct ((partition.piece t).inclusionOver M) g),
          ∃ hL : IsSeparatedDMFiniteType ((A.piece t).toStackOver M'),
            IsProperMorphismDMStacks hL hPiece' (s t) ∧
            IsFlatMorphismDMStacks (s t).left ∧
            IsPureRelativeDimensionDMStacks (s t).left 0)) := by
  have hCart : ∀ t : ι,
      ∃ r : StackOver.Hom (((partition.piece t).inverseImage g.left).toStackOver M')
        ((partition.piece t).toStackOver M),
        IsTwoCartesian r.left (((partition.piece t).inverseImage g.left).inclusionOver M').left
          ((partition.piece t).inclusionOver M).left g.left := by
    intro t
    obtain ⟨r, ⟨sq⟩⟩ := cartier_inverseImage_isTwoCartesian g (partition.piece t)
    exact ⟨r, ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩⟩
  have hrange : ∀ t : ι,
      (Set.range (points_map_continuous
          (((partition.piece t).inverseImage g.left).inclusionOver M').left).choose :
          Set (StackPoints M'.X)) =
        (points_map_continuous g.left).choose ⁻¹'
          (Set.range (points_map_continuous ((partition.piece t).inclusionOver M).left).choose :
            Set (StackPoints M.X)) :=
    fun t => closedSubstack_inverseImage_points_range g (partition.piece t)
  let A : ConePresentationPartition M' ι :=
    { piece := fun t => (partition.piece t).inverseImage g.left
      isOpen := fun t => by
        obtain ⟨r, hr⟩ := hCart t
        exact representableOpenImmersion_of_twoCartesian (isTwoCartesian_swap hr) (partition.isOpen t)
      disjoint := fun i j hij =>
        Eq.mp (congrArg₂ Disjoint (hrange i).symm (hrange j).symm)
          (Disjoint.preimage _ (partition.disjoint hij))
      covers :=
        (Set.iUnion_congr hrange).trans
          ((Set.preimage_iUnion (f := (points_map_continuous g.left).choose)).symm.trans
            ((congrArg ((points_map_continuous g.left).choose ⁻¹' ·) partition.covers).trans
              Set.preimage_univ)) }
  have hEquiv : ∀ t : ι,
      ∃ e : StackOver.Hom ((A.piece t).toStackOver M')
        (StackOver.twoFibreProduct ((partition.piece t).inclusionOver M) g),
        e.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso (((A.piece t).toStackOver M').X.toSchPseudofunctor ⟶
          M'.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
          (e.left ≫ (StackOver.twoFibreProductSnd ((partition.piece t).inclusionOver M) g).left)
          ((A.piece t).inclusionOver M').left) := by
    intro t
    obtain ⟨r, hr⟩ := hCart t
    obtain ⟨e, he, hsnd, _⟩ :=
      isTwoCartesian_equiv_twoFibreProduct g ((partition.piece t).inclusionOver M)
        ((A.piece t).inclusionOver M') r hr
    exact ⟨e, he, hsnd⟩
  choose s hs using hEquiv
  refine ⟨A, s, fun _ => rfl, fun t => ⟨(hs t).1, (hs t).2, fun hPiece' => ?_⟩⟩
  obtain ⟨eInv, heInv, _, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv (s t) (hs t).1
  have hL : IsSeparatedDMFiniteType ((A.piece t).toStackOver M') :=
    isSeparatedDMFiniteType_of_isFiberwiseEquiv eInv heInv hPiece'
  exact ⟨hL, equiv_isProper_flat_pureDimensionZero hL hPiece' (s t) (hs t).1⟩

end HodgeAtoms.Stack
