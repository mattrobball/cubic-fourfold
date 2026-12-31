module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_point_over_generic
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "XZ" Z =>
  HodgeAtoms.Stack.StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

namespace HodgeAtoms.Stack

universe u

/-- For a finite surjective scheme cover `p : X_Z ⟶ S` and a morphism `gZ` from a whole
integral closed substack `ZW` of `X_Z` to the whole substack of `S` making the square with
`p` an isomorphism, the image of `gZ` on field points is dense in the whole substack of `S`:
the image contains a point over the generic point, by surjectivity of the cover. -/
@[blueprint "finite_cover_gz_dense"]
theorem finiteCover_gz_dense
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralSubstack.IntegralClosedSubstack Y)
    (ν : IntegralSubstack.normalizationDatum Y W)
    (Z : Over (Spec (CommRingCat.of K)))
    [IsIntegral Z.left]
    [IsNormalScheme Z.left]
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ν.source)
    (hpCover : IsFiniteSurjectiveSchemeCoverDMStack ν.source Z p)
    (ZW : IntegralSubstack.IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hZWtop : ZW.W.objects.prop = ⊤)
    (gZ : StackOver.Hom (ZW.W.toStackOver
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
        (ν.sourceWhole.W.toStackOver ν.source))
    (hcomm : Nonempty (((show ZW.W.toStack.toSchPseudofunctor ⟶
          ν.sourceWhole.W.toStack.toSchPseudofunctor from
          gZ.left) ≫
          (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (ν.sourceWhole.W.inclusionOver ν.source).left)) ≅
        (show ZW.W.toStack.toSchPseudofunctor ⟶ (XZ Z).X.toSchPseudofunctor from
          (ZW.W.inclusionOver (XZ Z)).left) ≫
          (show (XZ Z).X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            p.left))) :
    @Dense (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack)
      {y | ∃ a : StackFieldPoint ZW.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (gZ.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩)} := by
  classical
  have hS : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  have hpCover' := hpCover
  obtain ⟨_hDM_S, _hSep_S, _hFT_S, hSepZ, hLFTZ, hQCZ, hRep, _hSurj⟩ := hpCover
  haveI : IsSeparated Z.hom := hSepZ
  haveI : LocallyOfFiniteType Z.hom := hLFTZ
  haveI : QuasiCompact Z.hom := hQCZ
  have hgood := @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) Z
    inferInstance inferInstance inferInstance
  have hZ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
  have hfin : IsRepresentableWith
      (fun {Z' : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z' ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z'),
          IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left :=
    ⟨hRep.1, hRep.2.1, fun T t => let ⟨R, hR⟩ := hRep.2.2 T t; ⟨R, hR.2⟩⟩
  have hp : IsProperMorphismDMStacks hZ hS p :=
    ⟨isProperMorphismDMStacks_of_representable_finite_qc hZ hS p hfin,
      isProperMorphismDMStacks_of_representable_finite_lft hZ hS p hfin,
      isProperMorphismDMStacks_of_representable_finite_separated hZ hS p hfin,
      isProperMorphismDMStacks_of_representable_finite_closed hZ hS p hfin⟩
  obtain ⟨z, η, hzη, hηgen⟩ :=
    finiteCover_point_overGeneric ν.source hS Z p hpCover' hZ hp ν.sourceWhole
  obtain ⟨wZ, hwZ⟩ := ZW.W.pointsMap_surjective_of_objects_top hZWtop z
  obtain ⟨aZW, haZW⟩ : ∃ a : StackFieldPoint ZW.W.toStack.toSchPseudofunctor,
      (Quot.mk _ a : dmFiniteTypeProperStacks.points ZW.W.toStack) = wZ :=
    ⟨Quot.out wZ, Quot.out_eq wZ⟩
  have hkey : (Quot.mk _ ⟨aZW.S, aZW.isSpecOfField,
        (gZ.left.app ⟨Opposite.op aZW.S⟩).toFunctor.obj aZW.x⟩ :
      dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) = η := by
    have hchoose : ∀ {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y),
        Classical.choose (exists_continuous_points_map_mk φ) = stackPointsMap φ := by
      intro X Y φ
      funext x
      obtain ⟨a, rfl⟩ := StackPoints.exists_rep x
      exact ((Classical.choose_spec (exists_continuous_points_map_mk φ)).2 a).trans
        (stackPointsMap_mk φ a.S a.isSpecOfField a.x).symm
    obtain ⟨ecomm⟩ := hcomm
    have hcomp : stackPointsMap (ν.sourceWhole.W.inclusionOver ν.source).left ∘
          stackPointsMap gZ.left =
        stackPointsMap p.left ∘
          stackPointsMap (ZW.W.inclusionOver (XZ Z)).left := by
      have e1 := stackPointsMap_comp_of_iso gZ.left
        (ν.sourceWhole.W.inclusionOver ν.source).left
        (Pseudofunctor.StrongTrans.vcomp (ZW.W.inclusionOver (XZ Z)).left p.left) ecomm
      have e2 := stackPointsMap_comp_of_iso (ZW.W.inclusionOver (XZ Z)).left p.left
        (Pseudofunctor.StrongTrans.vcomp (ZW.W.inclusionOver (XZ Z)).left p.left) (Iso.refl _)
      rw [e1, e2]
    apply ν.sourceWhole.W.pointsMap_injective
    have hL : ν.sourceWhole.W.pointsMap (Quot.mk _ ⟨aZW.S, aZW.isSpecOfField,
          (gZ.left.app ⟨Opposite.op aZW.S⟩).toFunctor.obj aZW.x⟩ :
        dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) =
        stackPointsMap p.left z := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver]
      have hb : (Quot.mk _ ⟨aZW.S, aZW.isSpecOfField,
            (gZ.left.app ⟨Opposite.op aZW.S⟩).toFunctor.obj aZW.x⟩ :
          dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) =
          stackPointsMap gZ.left (Quot.mk _ aZW :
            dmFiniteTypeProperStacks.points ZW.W.toStack) :=
        (stackPointsMap_mk gZ.left aZW.S aZW.isSpecOfField aZW.x).symm
      rw [hb]
      have hpt : stackPointsMap (ν.sourceWhole.W.inclusionOver ν.source).left
            (stackPointsMap gZ.left (Quot.mk _ aZW :
              dmFiniteTypeProperStacks.points ZW.W.toStack)) =
          stackPointsMap p.left
            (stackPointsMap (ZW.W.inclusionOver (XZ Z)).left (Quot.mk _ aZW :
              dmFiniteTypeProperStacks.points ZW.W.toStack)) :=
        congrFun hcomp (Quot.mk _ aZW :
          dmFiniteTypeProperStacks.points ZW.W.toStack)
      rw [hpt]
      have hZWpt : stackPointsMap (ZW.W.inclusionOver (XZ Z)).left
          (Quot.mk _ aZW : dmFiniteTypeProperStacks.points ZW.W.toStack) = z := by
        rw [ClosedSubstack.stackPointsMap_inclusionOver, haZW]
        exact hwZ
      rw [hZWpt]
    have hR : ν.sourceWhole.W.pointsMap η = stackPointsMap p.left z := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver]
      calc stackPointsMap (ν.sourceWhole.W.inclusionOver ν.source).left η
          = Classical.choose (exists_continuous_points_map_mk
              (ν.sourceWhole.W.inclusionOver ν.source).left) η :=
            congrFun (hchoose _).symm η
        _ = Classical.choose (exists_continuous_points_map_mk p.left) z := hzη.symm
        _ = stackPointsMap p.left z := congrFun (hchoose _) z
    rw [hL, hR]
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack
  have hdense : @closure _ (dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack)
      {y | ∃ a : StackFieldPoint ZW.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (gZ.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩)} = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hηgen]
    apply closure_mono
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨aZW, hkey.symm⟩
  exact dense_iff_closure_eq.mpr hdense

end HodgeAtoms.Stack
