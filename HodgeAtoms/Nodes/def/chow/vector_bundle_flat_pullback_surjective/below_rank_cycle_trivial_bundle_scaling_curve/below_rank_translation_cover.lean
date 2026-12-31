module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_point_over_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `below_rank_translation_map`: transporting a finite surjective scheme cover
across an isomorphism with the zero-section substack gives a proper dense-image morphism
with finite generic scheme fibre, compatible with the ambient morphism. -/
@[blueprint "below_rank_translation_cover"]
theorem belowRankTranslationCover
    {K : Type u} [Field K] {V : StackOver (Spec (CommRingCat.of K))}
    (hV : IsDeligneMumford V.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
    (W : IntegralSubstack.IntegralClosedSubstack V)
    (N : Over (Spec (CommRingCat.of K)))
    (ι : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom)))
      (W.W.toStackOver V))
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack (W.W.toStackOver V) N ι)
    (S : StackOver (Spec (CommRingCat.of K)))
    (hS : IsDeligneMumford S.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (D : IntegralSubstack.IntegralClosedSubstack S)
    (p : StackOver.Hom S V)
    (e : (D.W.toStackOver S).toOver ≅
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))).toOver)
    (hcomm0 : Nonempty (@Iso ((StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map N.hom))).X.toSchPseudofunctor ⟶
        V.X.toSchPseudofunctor)
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      ((e.inv.left.vcomp (D.W.inclusionOver S).left).vcomp p.left)
      (ι.left.vcomp (W.W.inclusionOver V).left))) :
    let r : StackOver.Hom (D.W.toStackOver S) (W.W.toStackOver V) :=
      show (D.W.toStackOver S).toOver ⟶ (W.W.toStackOver V).toOver from e.hom ≫ ι
    IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S D)
      (closedSubstack_inherits_stack_properties V W) r ∧
    Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from r.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from
          (W.W.inclusionOver V).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
          (D.W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from p.left)) ∧
    @Dense (dmFiniteTypeProperStacks.points W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
    ∃ (F : Type u) (hF : Field F)
      (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) W.W.toStack),
      closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ ∧
      ∃ (R : SpaceRep r.left rV) (U : Scheme.{u}) (e : yoneda.obj U ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
  classical
  have hcover' := hcover
  obtain ⟨_hDMW, _hSepW, _hFTW, hSepN, hLFTN, hQCN, hRepFin, _hRepSurj⟩ := hcover'
  haveI : IsSeparated N.hom := hSepN
  haveI : LocallyOfFiniteType N.hom := hLFTN
  haveI : QuasiCompact N.hom := hQCN
  have hW : IsDeligneMumford (W.W.toStackOver V).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver V) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver V) :=
    closedSubstack_inherits_stack_properties V W
  have hD : IsDeligneMumford (D.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (D.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (D.W.toStackOver S) :=
    closedSubstack_inherits_stack_properties S D
  have hgood := @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) N
    inferInstance inferInstance inferInstance
  have hB : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
  have hfinι : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsFinite (yoneda.preimage (e.hom ≫ q)))
      ι.left :=
    ⟨hRepFin.1, hRepFin.2.1, fun T t => let ⟨R, hR⟩ := hRepFin.2.2 T t; ⟨R, hR.2⟩⟩
  let r : StackOver.Hom (D.W.toStackOver S) (W.W.toStackOver V) :=
    show (D.W.toStackOver S).toOver ⟶ (W.W.toStackOver V).toOver from e.hom ≫ ι
  have hr_left : r.left = e.hom.left ≫ ι.left := rfl
  have heq_hom_inv : e.hom.left ≫ e.inv.left = 𝟙 D.W.toStack :=
    congrArg Over.Hom.left e.hom_inv_id
  have heq_inv_hom : e.inv.left ≫ e.hom.left =
      𝟙 (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))).X :=
    congrArg Over.Hom.left e.inv_hom_id
  have hfib : e.hom.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have h1 : (e.hom.left.app ⟨op T⟩).toFunctor ⋙
        (e.inv.left.app ⟨op T⟩).toFunctor = 𝟭 _ :=
      congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor) heq_hom_inv
    have h2 : (e.inv.left.app ⟨op T⟩).toFunctor ⋙
        (e.hom.left.app ⟨op T⟩).toFunctor = 𝟭 _ :=
      congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor) heq_inv_hom
    exact Functor.IsEquivalence.mk' _ (eqToIso h1.symm) (eqToIso h2)
  have hfinR : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsFinite (yoneda.preimage (e.hom ≫ q)))
      r.left := by
    rw [hr_left]
    exact IsRepresentableWith.precomp_fiberwiseEquiv e.hom.left hfib ι.left hfinι
  have hproper : IsProperMorphismDMStacks hD hW r :=
    ⟨isProperMorphismDMStacks_of_representable_finite_qc hD hW r hfinR,
      isProperMorphismDMStacks_of_representable_finite_lft hD hW r hfinR,
      isProperMorphismDMStacks_of_representable_finite_separated hD hW r hfinR,
      isProperMorphismDMStacks_of_representable_finite_closed hD hW r hfinR⟩
  have hpι : IsProperMorphismDMStacks hB hW ι :=
    ⟨isProperMorphismDMStacks_of_representable_finite_qc hB hW ι hfinι,
      isProperMorphismDMStacks_of_representable_finite_lft hB hW ι hfinι,
      isProperMorphismDMStacks_of_representable_finite_separated hB hW ι hfinι,
      isProperMorphismDMStacks_of_representable_finite_closed hB hW ι hfinι⟩
  obtain ⟨h0⟩ := hcomm0
  have hcA : r.left ≫ (W.W.inclusionOver V).left =
      e.hom.left ≫ (ι.left ≫ (W.W.inclusionOver V).left) := by
    rw [hr_left, Category.assoc]
  have hcB : e.hom.left ≫ ((e.inv.left ≫ (D.W.inclusionOver S).left) ≫ p.left) =
      (D.W.inclusionOver S).left ≫ p.left := by
    rw [← Category.assoc, ← Category.assoc, heq_hom_inv]
    exact congrArg (· ≫ p.left) (Category.id_comp _)
  let hcompIso : @Iso (D.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (r.left.vcomp (W.W.inclusionOver V).left)
      ((D.W.inclusionOver S).left.vcomp p.left) :=
    let i1 : @Iso (D.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
        CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (r.left.vcomp (W.W.inclusionOver V).left)
        (e.hom.left.vcomp (ι.left.vcomp (W.W.inclusionOver V).left)) := eqToIso hcA
    let i2 : @Iso (D.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
        CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (e.hom.left.vcomp (ι.left.vcomp (W.W.inclusionOver V).left))
        (e.hom.left.vcomp ((e.inv.left.vcomp (D.W.inclusionOver S).left).vcomp p.left)) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor)
        (e.hom.left : D.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))).X.toSchPseudofunctor)
        h0.symm
    let i3 : @Iso (D.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
        CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (e.hom.left.vcomp ((e.inv.left.vcomp (D.W.inclusionOver S).left).vcomp p.left))
        ((D.W.inclusionOver S).left.vcomp p.left) := eqToIso hcB
    i1 ≪≫ i2 ≪≫ i3
  have hchoose : ∀ {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y),
      Classical.choose (exists_continuous_points_map_mk φ) = stackPointsMap φ := by
    intro X Y φ
    funext x
    obtain ⟨a, rfl⟩ := StackPoints.exists_rep x
    exact ((Classical.choose_spec (exists_continuous_points_map_mk φ)).2 a).trans
      (stackPointsMap_mk φ a.S a.isSpecOfField a.x).symm
  let Wt := wholeIntegralClosedSubstack V W
  obtain ⟨z, w0top, hz, hw0gen⟩ :=
    finiteCover_point_overGeneric (W.W.toStackOver V) hW N ι hcover hB hpι Wt
  let inclTop := (Wt.W.inclusionOver (W.W.toStackOver V)).left
  let η := stackPointsMap inclTop w0top
  have hz'' : stackPointsMap ι.left z = η := by
    show stackPointsMap ι.left z = stackPointsMap inclTop w0top
    rw [← hchoose ι.left, ← hchoose inclTop]
    exact hz
  have hsurjTop : Function.Surjective (stackPointsMap inclTop) := by
    rw [ClosedSubstack.stackPointsMap_inclusionOver]
    exact Wt.W.pointsMap_surjective_of_objects_top (ClosedSubstack.top_objects_prop _)
  have hcontTop : @Continuous _ _
      (dmFiniteTypeProperStacks.pointsTopology Wt.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (stackPointsMap inclTop) := by
    have h := (Classical.choose_spec (exists_continuous_points_map_mk inclTop)).1
    rwa [hchoose inclTop] at h
  have hηgen : @closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      {η} = Set.univ := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wt.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Wt.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (W.W.toStackOver V).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (W.W.toStackOver V).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    apply Set.eq_univ_of_univ_subset
    intro y _
    obtain ⟨x, hx⟩ := hsurjTop y
    have hxcl : x ∈ @closure _ (dmFiniteTypeProperStacks.pointsTopology Wt.W.toStack)
        {w0top} := by
      rw [hw0gen]
      exact Set.mem_univ x
    have hpre : @closure _ (dmFiniteTypeProperStacks.pointsTopology Wt.W.toStack)
          {w0top} ⊆ stackPointsMap inclTop ⁻¹'
          @closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) {η} :=
      closure_minimal (by
        intro x hx
        have hx' : x = w0top := Set.mem_singleton_iff.mp hx
        rw [hx']
        show stackPointsMap inclTop w0top ∈
          @closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) {η}
        exact subset_closure
          (Set.mem_singleton (η : dmFiniteTypeProperStacks.points W.W.toStack)))
        (isClosed_closure.preimage hcontTop)
    have hmem : stackPointsMap inclTop x ∈
        @closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) {η} :=
      hpre hxcl
    rwa [hx] at hmem
  let aN : StackFieldPoint
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))).X.toSchPseudofunctor :=
    Quot.out z
  have haN : (Quot.mk _ aN :
      dmFiniteTypeProperStacks.points
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))).X) = z :=
    Quot.out_eq z
  let aD : StackFieldPoint (D.W.toStackOver S).toOver.left.toSchPseudofunctor :=
    ⟨aN.S, aN.isSpecOfField, (e.inv.left.app ⟨op aN.S⟩).toFunctor.obj aN.x⟩
  have hmkD : (Quot.mk _ aD :
      dmFiniteTypeProperStacks.points (D.W.toStackOver S).toOver.left) =
      stackPointsMap e.inv.left z := by
    rw [← haN]
    exact (stackPointsMap_mk e.inv.left aN.S aN.isSpecOfField aN.x).symm
  have hc1 : stackPointsMap (W.W.inclusionOver V).left ∘ stackPointsMap r.left =
      stackPointsMap ((D.W.inclusionOver S).left ≫ p.left) :=
    stackPointsMap_comp_of_iso r.left _ _ hcompIso
  have hc2 : stackPointsMap p.left ∘ stackPointsMap (D.W.inclusionOver S).left =
      stackPointsMap ((D.W.inclusionOver S).left ≫ p.left) :=
    stackPointsMap_comp_of_iso _ _ _ (Iso.refl _)
  have hc3 : stackPointsMap (D.W.inclusionOver S).left ∘ stackPointsMap e.inv.left =
      stackPointsMap (e.inv.left ≫ (D.W.inclusionOver S).left) :=
    stackPointsMap_comp_of_iso _ _ _ (Iso.refl _)
  have hc45 : stackPointsMap p.left ∘
        stackPointsMap (e.inv.left ≫ (D.W.inclusionOver S).left) =
      stackPointsMap (ι.left ≫ (W.W.inclusionOver V).left) :=
    stackPointsMap_comp_of_iso _ _ _ h0
  have hc6 : stackPointsMap (W.W.inclusionOver V).left ∘ stackPointsMap ι.left =
      stackPointsMap (ι.left ≫ (W.W.inclusionOver V).left) :=
    stackPointsMap_comp_of_iso _ _ _ (Iso.refl _)
  have hkey : (Quot.mk _ ⟨aD.S, aD.isSpecOfField,
        (r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩ :
      dmFiniteTypeProperStacks.points W.W.toStack) = η := by
    apply W.W.pointsMap_injective
    rw [show W.W.pointsMap (Quot.mk _ ⟨aD.S, aD.isSpecOfField,
            (r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩) =
        stackPointsMap (W.W.inclusionOver V).left
          (Quot.mk _ ⟨aD.S, aD.isSpecOfField,
            (r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩) from
      (congrFun (ClosedSubstack.stackPointsMap_inclusionOver V W.W) _).symm]
    have hmk2 : (Quot.mk _ ⟨aD.S, aD.isSpecOfField,
          (r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩ :
        dmFiniteTypeProperStacks.points (W.W.toStackOver V).toOver.left) =
        stackPointsMap r.left (Quot.mk _ aD) :=
      (stackPointsMap_mk r.left aD.S aD.isSpecOfField aD.x).symm
    rw [hmk2]
    show (stackPointsMap (W.W.inclusionOver V).left ∘ stackPointsMap r.left)
        (Quot.mk _ aD) = W.W.pointsMap η
    rw [hc1, ← hc2]
    show stackPointsMap p.left
        (stackPointsMap (D.W.inclusionOver S).left (Quot.mk _ aD)) = W.W.pointsMap η
    rw [hmkD]
    show stackPointsMap p.left
        ((stackPointsMap (D.W.inclusionOver S).left ∘ stackPointsMap e.inv.left) z) =
      W.W.pointsMap η
    rw [hc3]
    show (stackPointsMap p.left ∘
        stackPointsMap (e.inv.left ≫ (D.W.inclusionOver S).left)) z = W.W.pointsMap η
    rw [hc45, ← hc6]
    show stackPointsMap (W.W.inclusionOver V).left (stackPointsMap ι.left z) =
      W.W.pointsMap η
    rw [hz'']
    exact congrFun (ClosedSubstack.stackPointsMap_inclusionOver V W.W) η
  have hdense : @Dense (dmFiniteTypeProperStacks.points W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    refine dense_iff_closure_eq.mpr ?_
    apply Set.eq_univ_of_univ_subset
    rw [← hηgen]
    apply closure_mono
    intro y hy
    have hy' : y = η := Set.mem_singleton_iff.mp hy
    rw [hy']
    exact ⟨aD, hkey.symm⟩
  obtain ⟨a0, ha0⟩ : ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      (Quot.mk _ a : dmFiniteTypeProperStacks.points W.W.toStack) = η :=
    ⟨Quot.out η, Quot.out_eq η⟩
  obtain ⟨Fc, hFis, ⟨eS⟩⟩ := a0.isSpecOfField
  let ψ0 : StackInGroupoids.Hom (schemeStack a0.S) W.W.toStack :=
    (StackInGroupoids.yonedaEquiv a0.S W.W.toStack).inverse.obj a0.x
  have eψ0 : ((ψ0.app ⟨op a0.S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (a0.S ⟶ a0.S)) from ⟨⟨𝟙 a0.S⟩⟩)) ≅ a0.x :=
    (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId _)).app a0.x
  have hψ0pt : ∀ s : a0.S, StackPoints.ofScheme ψ0 s = η := by
    intro s
    rw [← ha0, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    apply Quot.sound
    refine ⟨Spec (a0.S.residueField s),
      ⟨a0.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      a0.S.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
      (W.W.toStack.toSchPseudofunctor.map
        (a0.S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso eψ0
  let hrV : StackInGroupoids.Hom
      (schemeStack (Spec (@CommRingCat.of ↥Fc (@Field.toCommRing ↥Fc hFis.toField))))
      W.W.toStack :=
    (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map eS.inv)).vcomp ψ0
  have hpre : ∀ w : ↥(Spec (@CommRingCat.of ↥Fc (@Field.toCommRing ↥Fc hFis.toField))),
      StackPoints.ofScheme hrV w =
      StackPoints.ofScheme ψ0 (eS.inv w) := by
    intro w
    exact StackPoints.ofScheme_precomp ψ0 eS.inv w
  have hpt : ∀ w : ↥(Spec (@CommRingCat.of ↥Fc (@Field.toCommRing ↥Fc hFis.toField))),
      StackPoints.ofScheme hrV w = η :=
    fun w => (hpre w).trans (hψ0pt _)
  refine ⟨hproper, ⟨hcompIso⟩, hdense, ↥Fc, hFis.toField, hrV, ?_, ?_⟩
  · rw [dmFiniteTypeProperStacks_pointsTopology] at hηgen
    exact (congrArg (fun y => closure {y}) (hpt _)).trans hηgen
  · obtain ⟨R, hRfin⟩ := hfinR.2.2 (Spec Fc) hrV
    exact ⟨R, hRfin⟩

end HodgeAtoms.Stack
