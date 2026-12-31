module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.«def».chow.chow_iso_push_pull
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.stackDeformationSpecialization_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst

/-!
# Vanishing of Cartier intersection on cycles disjoint from the deformation center

Proves:
1. `closedSubstackFundamentalChowClass_eq_zero_of_isEmpty`: an empty closed substack has
   zero fundamental Chow class in every degree.
2. `principalCartierChowIntersection_eq_zero_of_disjoint`: for a deformation to the normal
   cone `D` of `w : W ↪ Z` and a closed substack `S ⊂ Z` disjoint from `W`, any integral
   closed substack `V ⊂ D.total` lying over `S` has zero Cartier intersection with `D.zero`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Every integral closed substack admits a geometric point in its own stack. -/
theorem integralClosedSubstack_nonempty_geometricPoint_self
    {B : Scheme.{u}} {X : StackOver B} (W : IntegralClosedSubstack X) :
    Nonempty (GeometricPoint W.W.toStack) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have hpts : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible.toNonempty
  rw [dmFiniteTypeProperStacks_points_eq_stackPoints] at hpts
  obtain ⟨pt⟩ := hpts
  by_contra h
  exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint W.W.toStack h).false pt

/-- An empty closed substack has zero fundamental Chow class in every degree. -/
theorem closedSubstackFundamentalChowClass_eq_zero_of_isEmpty
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (F : ClosedSubstack X.X)
    (hEmpty : ¬ Nonempty (GeometricPoint F.toStack)) (k : ℤ) :
    closedSubstackFundamentalChowClass X hX F k = 0 := by
  let α := (closedSubstackFundamentalCycle_existsUnique X hX F k).exists.choose
  have hα : IsClosedSubstackFundamentalCycle X hX F k α :=
    (closedSubstackFundamentalCycle_existsUnique X hX F k).exists.choose_spec
  have hα_zero : α = 0 := by
    ext Z
    apply (hα Z).2
    intro hmax
    obtain ⟨pt⟩ := integralClosedSubstack_nonempty_geometricPoint_self Z.1
    have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : Z.1.W.toStack.toSchPseudofunctor.obj T),
        F.objects.prop T x.obj :=
      fun T x => hmax.1 T x.obj x.property
    let incl : StackInGroupoids.Hom Z.1.W.toStack F.toStack :=
      F.lift (Z.1.W.inclusionOver X).left (fun T w => hmem T w)
    exact hEmpty ⟨⟨pt.K, pt.point.vcomp incl⟩⟩
  change (rationalChowQuotientComparison X hX k).exists.choose (Submodule.Quotient.mk α) = 0
  rw [hα_zero]
  simp

/-- If `S ⊂ Z` is a closed substack disjoint from the center `w : W ↪ Z` of a deformation to the
normal cone `D`, then the Cartier intersection of `D.zero` with any integral closed substack
`V ⊂ D.total` lying over `S` vanishes. -/
theorem principalCartierChowIntersection_eq_zero_of_disjoint
    {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (hD : IsSeparatedDMFiniteType D.total)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (hi : IsProperMorphismDMStacks hC hD (D.zero.inclusionOver D.total))
    (ht : IsFlatMorphismDMStacks D.parameter)
    (S : ClosedSubstack Z.X)
    (hDisj : ∀ (pt : GeometricPoint W.X),
      ¬ S.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        (((pt.point.vcomp w.left).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩))
    (a : ℤ)
    (V : IntegralClosedSubstack D.total)
    (hVdim : V.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞))
    (ha : 0 ≤ a + 1)
    (hVS : V.W ≤ S.inverseImage D.projection.left) :
    let δ := (principalCartierChowIntersection_existsUnique hD D.zero hC hi
      D.parameter ht ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ a).exists.choose
    δ (closedSubstackFundamentalChowClass D.total hD V.W (a + 1)) = 0 := by
  intro δ
  have hδ := (principalCartierChowIntersection_existsUnique hD D.zero hC hi
    D.parameter ht ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ a).exists.choose_spec.2
    V hVdim ha
  by_cases hVC : V.W ≤ D.zero
  · exact hδ.1 hVC
  · obtain ⟨F, f, hCart, hEq⟩ := hδ.2 hVC
    rw [hEq]
    apply closedSubstackFundamentalChowClass_eq_zero_of_isEmpty (D.zero.toStackOver D.total) hC F
    rintro ⟨pt⟩
    -- Map `pt` into `C = D.zero`, then to `W` via `D.zeroProjection`, obtaining a geometric point of `W`.
    let ptC : GeometricPoint (D.zero.toStackOver D.total).X :=
      ⟨pt.K, pt.point.vcomp (F.inclusionOver (D.zero.toStackOver D.total)).left⟩
    let ptW : GeometricPoint W.X :=
      ⟨pt.K, ptC.point.vcomp D.zeroProjection.left⟩
    -- Also map `pt` into `V` via `f`, hence into `D.total`, where `V.W ≤ S.inverseImage D.projection`.
    let ptV := ((pt.point.vcomp f).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
      ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩
    have hS_V : S.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        ((D.projection.left.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj ptV.obj) :=
      (ClosedSubstack.mem_inverseImage_iff S D.projection.left _ _).mp
        (hVS ⟨op (Spec (CommRingCat.of pt.K))⟩ ptV.obj ptV.property)
    -- Use the 2-Cartesian square `hCart` and `D.zeroProjection_comm` to transport membership in `S`
    -- along the 2-isomorphism `D.projection(i_V(f(pt))) ≅ D.projection(i_C(i_F(pt))) ≅ w(zeroProjection(i_F(pt)))`.
    obtain ⟨comm⟩ := hCart.twoCell
    obtain ⟨eZero⟩ := D.zeroProjection_comm
    have hIso1 :
        ((D.projection.left.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj ptV.obj) ≅
        ((D.projection.left.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          (((ptC.point.vcomp (D.zero.inclusionOver D.total).left).app
            ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
            ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩)) :=
      (D.projection.left.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm
          ⟨op (Spec (CommRingCat.of pt.K))⟩)).app
          ((pt.point.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
            ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩))
    have hIso2 :
        ((D.projection.left.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          (((ptC.point.vcomp (D.zero.inclusionOver D.total).left).app
            ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
            ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩)) ≅
        (((ptW.point.vcomp w.left).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩) :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eZero.symm
          ⟨op (Spec (CommRingCat.of pt.K))⟩)).app
        ((ptC.point.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩))
    haveI : (S.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩).IsClosedUnderIsomorphisms :=
      S.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    have hS_W : S.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        (((ptW.point.vcomp w.left).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩) :=
      CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        (hIso1 ≪≫ hIso2) hS_V
    exact hDisj ptW hS_W

/-- Generalization of `reducedImage_le_of_factorTarget` to an arbitrary target closed substack `S`. -/
theorem reducedImage_le_of_closedSubstack {B : Scheme.{u}} {X Y : StackOver B}
    (W : IntegralClosedSubstack X) (φ : StackOver.Hom X Y)
    (V' : IntegralClosedSubstack Y)
    (r' : StackOver.Hom (W.W.toStackOver X) (V'.W.toStackOver Y))
    (hcomm' : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V'.W.toStack.toSchPseudofunctor from
          r'.left) ≫
          (show V'.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V'.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from φ.left)))
    (hdense' : @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (S : ClosedSubstack Y.X)
    (r : StackOver.Hom (W.W.toStackOver X) (S.toStackOver Y))
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ S.toStack.toSchPseudofunctor from
          r.left) ≫
          (show S.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (S.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from φ.left))) :
    V'.W ≤ S := by
  let tY : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let tS : TopologicalSpace (dmFiniteTypeProperStacks.points S.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology S.toStack
  let tV' : TopologicalSpace (dmFiniteTypeProperStacks.points V'.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V'.W.toStack
  obtain ⟨i, hi, hmap⟩ := S.exists_isClosedEmbedding_points
  obtain ⟨i', hiEmb, hmap'⟩ := V'.W.exists_isClosedEmbedding_points
  let D : Set (dmFiniteTypeProperStacks.points Y.X) :=
    {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points Y.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          ((r'.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩)}
  have hD' : i' '' {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} = D := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, hmap' ⟨a.S, a.isSpecOfField,
        (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, hmap' ⟨a.S, a.isSpecOfField,
        (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩⟩
  have hDsub : D ⊆ Set.range i := by
    rintro y ⟨a, rfl⟩
    let e : ((show W.W.toStack.toSchPseudofunctor ⟶ V'.W.toStack.toSchPseudofunctor from
        r'.left) ≫
        (show V'.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V'.W.inclusionOver Y).left)) ≅
        ((show W.W.toStack.toSchPseudofunctor ⟶ S.toStack.toSchPseudofunctor from
          r.left) ≫
          (show S.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (S.inclusionOver Y).left)) :=
      (Classical.choice hcomm').trans (Classical.choice hcomm).symm
    have hpt : (show dmFiniteTypeProperStacks.points Y.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          ((r'.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩) := by
      refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      let m : ((V'.W.inclusionOver Y).left.app ⟨op a.S⟩).toFunctor.obj
            ((r'.left.app ⟨op a.S⟩).toFunctor.obj a.x) ⟶
          ((S.inclusionOver Y).left.app ⟨op a.S⟩).toFunctor.obj
            ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x) :=
        (e.hom.as.app ⟨op a.S⟩).toNatTrans.app a.x
      have hm := (Y.X.isGroupoid a.S).all_isIso m
      exact (Y.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso
        (@asIso _ _ _ _ m hm)
    exact ⟨_, (hmap ⟨a.S, a.isSpecOfField,
      (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩).trans hpt.symm⟩
  have hrange' : Set.range i' ⊆ Set.range i := by
    have hclosure : Set.range i' = closure D := by
      apply le_antisymm
      · rw [← hD', ← Set.image_univ, ← hdense'.closure_eq]
        exact image_closure_subset_closure_image hiEmb.continuous
      · exact closure_minimal (hD' ▸ Set.image_subset_range _ _) hiEmb.isClosed_range
    rw [hclosure]
    exact closure_minimal hDsub hi.isClosed_range
  apply ClosedSubstack.le_iff.mpr
  intro T z hz
  refine IntegralClosedSubstack.map_mem_of_fieldPoints V' (V'.W.inclusionOver Y).left S
    (fun a => ?_) T ⟨z, hz⟩
  obtain ⟨q, hq⟩ : i' (show dmFiniteTypeProperStacks.points V'.W.toStack from
      Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range i :=
    hrange' ⟨_, rfl⟩
  induction q using Quot.ind with
  | mk b =>
    exact ClosedSubstack.mem_of_points_eq S ⟨a.S, a.isSpecOfField, a.x.obj⟩
      ⟨b.S, b.isSpecOfField, b.x.obj⟩
      (by rw [← hmap' a, ← hq]; exact hmap ⟨b.S, b.isSpecOfField, b.x⟩) b.x.property

/-- Every component of a cycle pushed forward along an arbitrary closed substack inclusion
`S ↪ X` is contained in `S`. -/
theorem cyclePushforward_closedSubstack_support
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (S : ClosedSubstack X.X)
    (hS : IsSeparatedDMFiniteType (S.toStackOver X))
    (hi : IsProperMorphismDMStacks hS hX (S.inclusionOver X))
    (k : ℤ) (α : rationalCycleGroupDMStack (S.toStackOver X) hS.1 hS.2.1 hS.2.2 k) :
    ∀ V ∈ (cyclePushforward hS hX (S.inclusionOver X) hi k α).support, V.1.W ≤ S := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add]
    intro V hV
    rcases Finset.mem_union.mp (Finsupp.support_add hV) with h | h
    · exact ha V h
    · exact hb V h
  | single w c =>
    rw [← Finsupp.smul_single_one w c, map_smul]
    intro V hV
    have h := Finsupp.support_smul hV
    obtain ⟨A, r, d, _, hcomm, hdense, _, heq, hzero⟩ :=
      cyclePushforward_single_spec hS hX (S.inclusionOver X) hi k w
    by_cases hdim : A.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · rw [heq hdim, Finsupp.mem_support_single] at h
      rcases h with ⟨rfl, _⟩
      exact reducedImage_le_of_closedSubstack w.1 (S.inclusionOver X) A r hcomm hdense
        S (w.1.W.inclusionOver (S.toStackOver X)) ⟨Iso.refl _⟩
    · rw [hzero hdim] at h
      simp at h

/-- For an integral closed substack `V` of dimension `k ≥ 0`, its fundamental Chow class is a
nonzero rational multiple of the cycle generator `Finsupp.single ⟨V, hVdim, hk⟩ 1`. -/
theorem closedSubstackFundamentalChowClass_eq_smul_single
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (V : IntegralClosedSubstack X) (k : ℤ)
    (hVdim : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k) :
    ∃ c : ℚ, c ≠ 0 ∧
      closedSubstackFundamentalChowClass X hX V.W k =
        c • (rationalChowQuotientComparison X hX k).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨V, hVdim, hk⟩ (1 : ℚ))) := by
  let α := (closedSubstackFundamentalCycle_existsUnique X hX V.W k).exists.choose
  have hα : IsClosedSubstackFundamentalCycle X hX V.W k α :=
    (closedSubstackFundamentalCycle_existsUnique X hX V.W k).exists.choose_spec
  have hmax : V.W ≤ V.W ∧ ∀ Y : IntegralClosedSubstack X, Y.W ≤ V.W → V.W ≤ Y.W → Y.W ≤ V.W :=
    ⟨le_rfl, fun _ h1 _ => h1⟩
  obtain ⟨⟨A, hA, p, hpEt, hpSurj, a, ha⟩, hval⟩ := (hα ⟨V, hVdim, hk⟩).1 hmax
  haveI : IsLocallyNoetherian A := hA
  have hcoef : α ⟨V, hVdim, hk⟩ =
      ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ) :=
    hval A hA p a hpEt hpSurj ha
  have hne_zero : α ⟨V, hVdim, hk⟩ ≠ 0 := by
    rw [hcoef, SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply A a ha.1]
    have hne_top := SchemeFundamentalCyclePreparation.genericStalk_length_ne_top A ⟨a, ha.1⟩
    have hpos : (0 : ℕ∞) <
        Module.length (A.presheaf.stalk a) (A.presheaf.stalk a) := Module.length_pos
    have htoNat : 0 <
        (Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat :=
      ENat.toNat_pos hpos.ne' hne_top
    exact_mod_cast htoNat.ne'
  have hα_single : α = α ⟨V, hVdim, hk⟩ • Finsupp.single ⟨V, hVdim, hk⟩ (1 : ℚ) := by
    ext Z
    by_cases hZ : Z = ⟨V, hVdim, hk⟩
    · subst hZ
      simp
    · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hZ, smul_zero]
      apply (hα Z).2
      intro hmaxZ
      have hVZ : V.W ≤ Z.1.W := hmaxZ.2 V le_rfl hmaxZ.1
      have hEq : Z.1.W = V.W := le_antisymm hmaxZ.1 hVZ
      exact hZ (Subtype.ext (integralClosedSubstack_eq_of_W_eq hEq))
  refine ⟨α ⟨V, hVdim, hk⟩, hne_zero, ?_⟩
  change (rationalChowQuotientComparison X hX k).exists.choose (Submodule.Quotient.mk α) = _
  nth_rewrite 1 [hα_single]
  rw [Submodule.Quotient.mk_smul, map_smul]

/-- For a closed substack `S ⊂ Z` disjoint from the center `w : W ↪ Z` of a deformation `D`,
the Cartier intersection with `D.zero` annihilates every rational Chow class pushed forward
from `S_D = S.inverseImage D.projection.left`. -/
theorem principalCartierChowIntersection_comp_closedPushforward_eq_zero_of_disjoint
    {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (hD : IsSeparatedDMFiniteType D.total)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (hi : IsProperMorphismDMStacks hC hD (D.zero.inclusionOver D.total))
    (ht : IsFlatMorphismDMStacks D.parameter)
    (S : ClosedSubstack Z.X)
    (hDisj : ∀ (pt : GeometricPoint W.X),
      ¬ S.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        (((pt.point.vcomp w.left).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩))
    (a : ℤ)
    (hSD : IsSeparatedDMFiniteType ((S.inverseImage D.projection.left).toStackOver D.total))
    (hiSD : IsProperMorphismDMStacks hSD hD
      ((S.inverseImage D.projection.left).inclusionOver D.total))
    (β : rationalChowGroup ((S.inverseImage D.projection.left).toStackOver D.total).X (a + 1)) :
    let δ := (principalCartierChowIntersection_existsUnique hD D.zero hC hi
      D.parameter ht ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ a).exists.choose
    δ (chowProperPushforward K (a + 1) hSD hD
      ((S.inverseImage D.projection.left).inclusionOver D.total) hiSD β) = 0 := by
  classical
  intro δ
  let S_D := S.inverseImage D.projection.left
  let eSD := (rationalChowQuotientComparison (S_D.toStackOver D.total) hSD (a + 1)).exists.choose
  let eD := (rationalChowQuotientComparison D.total hD (a + 1)).exists.choose
  obtain ⟨cyc, hcyc⟩ := Submodule.Quotient.mk_surjective _ (eSD.symm β)
  have hβ : β = eSD (Submodule.Quotient.mk cyc) := by
    rw [hcyc, LinearEquiv.apply_symm_apply]
  rw [hβ]
  rw [chowProperPushforward_cycleClass hSD hD (S_D.inclusionOver D.total) hiSD (a + 1) cyc]
  let cycD := cyclePushforward hSD hD (S_D.inclusionOver D.total) hiSD (a + 1) cyc
  show δ (eD (Submodule.Quotient.mk cycD)) = 0
  have hSupp : ∀ V ∈ cycD.support, V.1.W ≤ S_D :=
    cyclePushforward_closedSubstack_support hD S_D hSD hiSD (a + 1) cyc
  have hSum : cycD = ∑ V ∈ cycD.support, cycD V • Finsupp.single V (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single cycD]
    simp only [Finsupp.sum, Finsupp.smul_single_one]
  rw [hSum, ← Submodule.mkQ_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun V hV => ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, map_smul, map_smul]
  obtain ⟨c, hc, hFund⟩ :=
    closedSubstackFundamentalChowClass_eq_smul_single D.total hD V.1 (a + 1) V.2.1 V.2.2
  have hZeroFund : δ (closedSubstackFundamentalChowClass D.total hD V.1.W (a + 1)) = 0 :=
    principalCartierChowIntersection_eq_zero_of_disjoint D hD hC hi ht S hDisj a V.1 V.2.1 V.2.2
      (hSupp V hV)
  rw [hFund, map_smul] at hZeroFund
  have hZeroSingle : δ (eD (Submodule.Quotient.mk (Finsupp.single V (1 : ℚ)))) = 0 :=
    (smul_eq_zero.mp hZeroFund).resolve_left hc
  rw [hZeroSingle, smul_zero]

/-- If a class `x ∈ A_a(Z)` lifts on `D.total` to a class pushed forward from
`S_D = S.inverseImage D.projection.left` (where `S ⊂ Z` is disjoint from the center `W`),
then its specialization to the normal cone `D.zero` vanishes. -/
theorem stackDeformationSpecialization_eq_zero_of_disjoint_lift
    {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z)
    (hD : IsSeparatedDMFiniteType D.total)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (S : ClosedSubstack Z.X)
    (hDisj : ∀ (pt : GeometricPoint W.X),
      ¬ S.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        (((pt.point.vcomp w.left).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩))
    (a : ℤ)
    (hSD : IsSeparatedDMFiniteType ((S.inverseImage D.projection.left).toStackOver D.total))
    (hiSD : IsProperMorphismDMStacks hSD hD
      ((S.inverseImage D.projection.left).inclusionOver D.total))
    (x : rationalChowGroup Z.X a)
    (hLift : ∀ (hU : IsSeparatedDMFiniteType (D.zero.openComplement D.total).1)
      (hj : IsFlatMorphismDMStacks (D.zero.openComplement D.total).2.left)
      (hjdim : IsPureRelativeDimensionDMStacks (D.zero.openComplement D.total).2.left 0),
      ∃ β : rationalChowGroup ((S.inverseImage D.projection.left).toStackOver D.total).X (a + 1),
        rationalChowReindex (Int.add_zero (a + 1))
            (rationalChowFlatPullback hU hD (D.zero.openComplement D.total).2 hj 0 hjdim (a + 1)
              (chowProperPushforward K (a + 1) hSD hD
                ((S.inverseImage D.projection.left).inclusionOver D.total) hiSD β)) =
          rationalChowFlatPullback hU hZ D.openProjection hp 1 hpdim a x) :
    (stackDeformationSpecialization_existsUnique D hZ hD ht hp hpdim a).exists.choose x = 0 := by
  obtain ⟨hC, hU, hi, hj, hjdim, hSpec⟩ :=
    (stackDeformationSpecialization_existsUnique D hZ hD ht hp hpdim a).exists.choose_spec
  obtain ⟨β, hβ⟩ := hLift hU hj hjdim
  rw [hSpec x (chowProperPushforward K (a + 1) hSD hD
    ((S.inverseImage D.projection.left).inclusionOver D.total) hiSD β) hβ]
  exact principalCartierChowIntersection_comp_closedPushforward_eq_zero_of_disjoint
    D hD hC hi ht S hDisj a hSD hiSD β

/-- Off-diagonal specialization vanishing: if `S ⊂ Z` is a closed substack disjoint from the
center `w : W ↪ Z` of a deformation `D`, then given the open-complement identifications
`U_S ≃ P₁ = S ×_Z U` and `U_S ≃ P₂ = S_D ×_{D.total} U` over `U` (and `S_D`), the
deformation specialization of any rational Chow class pushed forward from `S` vanishes. -/
theorem stackDeformationSpecialization_comp_closedPushforward_eq_zero_of_disjoint
    {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z)
    (hD : IsSeparatedDMFiniteType D.total)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (S : ClosedSubstack Z.X)
    (hDisj : ∀ (pt : GeometricPoint W.X),
      ¬ S.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        (((pt.point.vcomp w.left).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩))
    (a : ℤ)
    (hS : IsSeparatedDMFiniteType (S.toStackOver Z))
    (hiS : IsProperMorphismDMStacks hS hZ (S.inclusionOver Z))
    (y : rationalChowGroup (S.toStackOver Z).X a)
    (hFibreEquiv :
      let S_D := S.inverseImage D.projection.left
      let Z_S := D.zero.inverseImage (S_D.inclusionOver D.total).left
      let U := (D.zero.openComplement D.total).1
      let j := (D.zero.openComplement D.total).2
      let U_S := (Z_S.openComplement (S_D.toStackOver D.total)).1
      let j_S := (Z_S.openComplement (S_D.toStackOver D.total)).2
      let P₁ := StackOver.twoFibreProduct (S.inclusionOver Z) D.openProjection
      let P₂ := StackOver.twoFibreProduct (S_D.inclusionOver D.total) j
      IsFlatMorphismDMStacks (StackOver.twoFibreProductFst (S.inclusionOver Z) D.openProjection).left ∧
      IsPureRelativeDimensionDMStacks
        (StackOver.twoFibreProductFst (S.inclusionOver Z) D.openProjection).left 1 ∧
      IsFlatMorphismDMStacks (StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j).left ∧
      IsPureRelativeDimensionDMStacks
        (StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j).left 0 ∧
      ∃ (e₁ : StackOver.Hom U_S P₁) (e₂ : StackOver.Hom U_S P₂),
        e₁.left.IsFiberwiseEquiv ∧ e₂.left.IsFiberwiseEquiv ∧
        (show StackOver.Hom U_S U from
            (show StackOver.toOver U_S ⟶ StackOver.toOver P₁ from e₁) ≫
              (show StackOver.toOver P₁ ⟶ StackOver.toOver U from
                StackOver.twoFibreProductSnd (S.inclusionOver Z) D.openProjection)) =
          (show StackOver.Hom U_S U from
            (show StackOver.toOver U_S ⟶ StackOver.toOver P₂ from e₂) ≫
              (show StackOver.toOver P₂ ⟶ StackOver.toOver U from
                StackOver.twoFibreProductSnd (S_D.inclusionOver D.total) j)) ∧
        (show StackOver.Hom U_S (S_D.toStackOver D.total) from
          (show StackOver.toOver U_S ⟶ StackOver.toOver P₂ from e₂) ≫
            (show StackOver.toOver P₂ ⟶ StackOver.toOver (S_D.toStackOver D.total) from
              StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j)) = j_S) :
    (stackDeformationSpecialization_existsUnique D hZ hD ht hp hpdim a).exists.choose
      (chowProperPushforward K a hS hZ (S.inclusionOver Z) hiS y) = 0 := by
  let S_D := S.inverseImage D.projection.left
  let Z_S := D.zero.inverseImage (S_D.inclusionOver D.total).left
  let U := (D.zero.openComplement D.total).1
  let j := (D.zero.openComplement D.total).2
  let U_S := (Z_S.openComplement (S_D.toStackOver D.total)).1
  let j_S := (Z_S.openComplement (S_D.toStackOver D.total)).2
  let P₁ := StackOver.twoFibreProduct (S.inclusionOver Z) D.openProjection
  let P₂ := StackOver.twoFibreProduct (S_D.inclusionOver D.total) j
  obtain ⟨hSD, _, hiSD, _, _, _, _⟩ := chowLocalizationSequence D.total S_D hD
  obtain ⟨_, hUS, _, hjS, hjSdim, _, hLocSD⟩ :=
    chowLocalizationSequence (S_D.toStackOver D.total) Z_S hSD
  obtain ⟨hp1Flat, hp1Dim, hp2Flat, hp2Dim, e₁, e₂, he₁Equiv, he₂Equiv, hSndEq, hFstEq⟩ :=
    hFibreEquiv
  apply stackDeformationSpecialization_eq_zero_of_disjoint_lift D hZ hD ht hp hpdim S hDisj a
    hSD hiSD (chowProperPushforward K a hS hZ (S.inclusionOver Z) hiS y)
  intro hU hj hjdim
  obtain ⟨hP₁, hSnd₁Prop, hBC₁⟩ :=
    flatProperBaseChange hS hZ hU (S.inclusionOver Z) hiS D.openProjection hp 1 hpdim
      hp1Flat hp1Dim a
  obtain ⟨hP₂, hSnd₂Prop, hBC₂⟩ :=
    flatProperBaseChange hSD hD hU (S_D.inclusionOver D.total) hiSD j hj 0 hjdim
      hp2Flat hp2Dim (a + 1)
  obtain ⟨he₁Prop, he₁Flat, he₁Dim⟩ :=
    equiv_isProper_flat_pureDimensionZero hUS hP₁ e₁ he₁Equiv
  obtain ⟨he₂Prop, he₂Flat, he₂Dim⟩ :=
    equiv_isProper_flat_pureDimensionZero hUS hP₂ e₂ he₂Equiv
  let yP₁ : rationalChowGroup P₁.X (a + 1) :=
    rationalChowFlatPullback hP₁ hS (StackOver.twoFibreProductFst _ _) hp1Flat 1 hp1Dim a y
  let αUS : rationalChowGroup U_S.X (a + 1) :=
    rationalChowReindex (Int.add_zero (a + 1))
      (rationalChowFlatPullback hUS hP₁ e₁ he₁Flat 0 he₁Dim (a + 1) yP₁)
  obtain ⟨_, _, _, _, hSurj⟩ := hLocSD (a + 1)
  obtain ⟨β, hβ⟩ := hSurj αUS
  refine ⟨β, ?_⟩
  have hLHS : rationalChowFlatPullback hU hD j hj 0 hjdim (a + 1)
        (chowProperPushforward K (a + 1) hSD hD (S_D.inclusionOver D.total) hiSD β) =
      chowProperPushforward K (a + 1 + ((0 : ℕ) : ℤ)) hP₂ hU
        (StackOver.twoFibreProductSnd (S_D.inclusionOver D.total) j) hSnd₂Prop
        (rationalChowFlatPullback hP₂ hSD
          (StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j) hp2Flat 0 hp2Dim (a + 1) β) :=
    LinearMap.congr_fun hBC₂ β
  have hRHS : rationalChowFlatPullback hU hZ D.openProjection hp 1 hpdim a
        (chowProperPushforward K a hS hZ (S.inclusionOver Z) hiS y) =
      chowProperPushforward K (a + ((1 : ℕ) : ℤ)) hP₁ hU
        (StackOver.twoFibreProductSnd (S.inclusionOver Z) D.openProjection) hSnd₁Prop yP₁ :=
    LinearMap.congr_fun hBC₁ y
  rw [hLHS, hRHS]
  have hIso₁ := chowIso_push_pull hUS hP₁ e₁ he₁Flat he₁Dim he₁Prop he₁Equiv (a + 1) yP₁
  have hIso₂ := chowIso_push_pull hUS hP₂ e₂ he₂Flat he₂Dim he₂Prop he₂Equiv
    (a + 1 + ((0 : ℕ) : ℤ))
    (rationalChowFlatPullback hP₂ hSD
      (StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j) hp2Flat 0 hp2Dim (a + 1) β)
  obtain ⟨hCompFlat, hCompDim, hCompPB⟩ :=
    rationalChowFlatPullback_comp hUS hP₂ hSD e₂
      (StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j)
      he₂Flat hp2Flat 0 0 he₂Dim hp2Dim (a + 1)
  have hPullEq : rationalChowFlatPullback hUS hP₂ e₂ he₂Flat 0 he₂Dim (a + 1 + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hP₂ hSD
          (StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j) hp2Flat 0 hp2Dim (a + 1) β) =
      rationalChowReindex (show a + 1 + ((0 : ℕ) : ℤ) = a + 1 + ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback hUS hSD j_S hjS 0 hjSdim (a + 1) β) := by
    rw [← hCompPB β]
    have hCongr : ∀ (f g : StackOver.Hom U_S (S_D.toStackOver D.total)) (_ : f = g)
        (hf₁ : IsFlatMorphismDMStacks f.left) (hd₁ : IsPureRelativeDimensionDMStacks f.left (0 + 0))
        (hf₂ : IsFlatMorphismDMStacks g.left) (hd₂ : IsPureRelativeDimensionDMStacks g.left 0),
        rationalChowReindex (show a + 1 + ((0 + 0 : ℕ) : ℤ) = a + 1 + ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) by omega)
          (rationalChowFlatPullback hUS hSD f hf₁ (0 + 0) hd₁ (a + 1) β) =
        rationalChowReindex (show a + 1 + ((0 : ℕ) : ℤ) = a + 1 + ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) by omega)
          (rationalChowFlatPullback hUS hSD g hf₂ 0 hd₂ (a + 1) β) := by
      intro f g e _ _ _ _; subst e; rfl
    exact hCongr _ _ hFstEq hCompFlat hCompDim hjS hjSdim
  have hPush₁ : chowProperPushforward K (a + 1) hP₁ hU
        (StackOver.twoFibreProductSnd (S.inclusionOver Z) D.openProjection) hSnd₁Prop yP₁ =
      chowProperPushforward K (a + 1) hUS hU
        (show StackOver.Hom U_S U from
          (show StackOver.toOver U_S ⟶ StackOver.toOver P₁ from e₁) ≫
            (show StackOver.toOver P₁ ⟶ StackOver.toOver U from
              StackOver.twoFibreProductSnd (S.inclusionOver Z) D.openProjection))
        (dmStackProperComposition hUS hP₁ hU e₁ _ he₁Prop hSnd₁Prop) αUS := by
    rw [(chowProperPushforward_comp K (a + 1) hUS hP₁ hU e₁ _ he₁Prop hSnd₁Prop).2]
    dsimp only [LinearMap.comp_apply]
    refine congrArg (chowProperPushforward K (a + 1) hP₁ hU
      (StackOver.twoFibreProductSnd (S.inclusionOver Z) D.openProjection) hSnd₁Prop) ?_
    dsimp only [αUS]
    have hRe : ∀ {d₁ d₂ : ℤ} (e : d₁ = d₂) (x : rationalChowGroup U_S.X d₁),
        chowProperPushforward K d₂ hUS hP₁ e₁ he₁Prop (rationalChowReindex e x) =
          rationalChowReindex e (chowProperPushforward K d₁ hUS hP₁ e₁ he₁Prop x) := by
      intro d₁ d₂ e x; subst e; rfl
    rw [hRe]
    simpa [rationalChowReindex_apply] using hIso₁.symm
  have hPush₂ : rationalChowReindex (Int.add_zero (a + 1))
        (chowProperPushforward K (a + 1 + ((0 : ℕ) : ℤ)) hP₂ hU
          (StackOver.twoFibreProductSnd (S_D.inclusionOver D.total) j) hSnd₂Prop
          (rationalChowFlatPullback hP₂ hSD
            (StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j) hp2Flat 0 hp2Dim (a + 1) β)) =
      chowProperPushforward K (a + 1) hUS hU
        (show StackOver.Hom U_S U from
          (show StackOver.toOver U_S ⟶ StackOver.toOver P₂ from e₂) ≫
            (show StackOver.toOver P₂ ⟶ StackOver.toOver U from
              StackOver.twoFibreProductSnd (S_D.inclusionOver D.total) j))
        (dmStackProperComposition hUS hP₂ hU e₂ _ he₂Prop hSnd₂Prop) αUS := by
    have hβ' : rationalChowReindex (Int.add_zero (a + 1))
        (rationalChowFlatPullback hUS hSD j_S hjS 0 hjSdim (a + 1) β) = αUS := by
      have hC : ∀ {d₁ d₂ : ℤ} (e : d₁ = d₂)
          (f : rationalChowGroup (S_D.toStackOver D.total).X (a + 1) →ₗ[ℚ]
            rationalChowGroup U_S.X d₁),
          (cast (congrArg (fun d => rationalChowGroup (S_D.toStackOver D.total).X (a + 1) →ₗ[ℚ]
              rationalChowGroup U_S.X d) e) f) β =
            cast (congrArg (rationalChowGroup U_S.X) e) (f β) := by
        intro d₁ d₂ e f; subst e; rfl
      rw [rationalChowReindex_apply]
      refine (hC (Int.add_zero (a + 1)) _).symm.trans ?_
      exact hβ
    rw [(chowProperPushforward_comp K (a + 1) hUS hP₂ hU e₂ _ he₂Prop hSnd₂Prop).2]
    dsimp only [LinearMap.comp_apply]
    have hStep : rationalChowReindex (Int.add_zero (a + 1))
        (chowProperPushforward K (a + 1 + ((0 : ℕ) : ℤ)) hP₂ hU
          (StackOver.twoFibreProductSnd (S_D.inclusionOver D.total) j) hSnd₂Prop
          (rationalChowFlatPullback hP₂ hSD
            (StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j) hp2Flat 0 hp2Dim (a + 1) β)) =
        chowProperPushforward K (a + 1) hP₂ hU
          (StackOver.twoFibreProductSnd (S_D.inclusionOver D.total) j) hSnd₂Prop
          (rationalChowReindex (Int.add_zero (a + 1))
            (rationalChowFlatPullback hP₂ hSD
              (StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j) hp2Flat 0 hp2Dim (a + 1) β)) := by
      have hCongrR : ∀ {d₁ d₂ : ℤ} (e : d₁ = d₂) (x : rationalChowGroup P₂.X d₁),
          rationalChowReindex e
            (chowProperPushforward K d₁ hP₂ hU
              (StackOver.twoFibreProductSnd (S_D.inclusionOver D.total) j) hSnd₂Prop x) =
          chowProperPushforward K d₂ hP₂ hU
            (StackOver.twoFibreProductSnd (S_D.inclusionOver D.total) j) hSnd₂Prop
            (rationalChowReindex e x) := by
        intro d₁ d₂ e x; subst e; rfl
      exact hCongrR (Int.add_zero (a + 1)) _
    rw [hStep]
    congr 1
    rw [← hβ']
    have hIso₂' := congrArg (rationalChowReindex (Int.add_zero (a + 1))) hIso₂
    rw [hPullEq] at hIso₂'
    have hRePush : ∀ {d₁ d₂ : ℤ} (e : d₁ = d₂) (x : rationalChowGroup U_S.X d₁),
        rationalChowReindex e (chowProperPushforward K d₁ hUS hP₂ e₂ he₂Prop x) =
          chowProperPushforward K d₂ hUS hP₂ e₂ he₂Prop (rationalChowReindex e x) := by
      intro d₁ d₂ e x; subst e; rfl
    have hCastPush : ∀ {d₁ d₂ : ℤ} (e : d₁ = d₂) (x : rationalChowGroup U_S.X d₁),
        cast (congrArg (rationalChowGroup P₂.X) e)
            (chowProperPushforward K d₁ hUS hP₂ e₂ he₂Prop x) =
          chowProperPushforward K d₂ hUS hP₂ e₂ he₂Prop
            (cast (congrArg (rationalChowGroup U_S.X) e) x) := by
      intro d₁ d₂ e x; subst e; rfl
    simpa [rationalChowReindex_apply, hRePush, hCastPush] using hIso₂'.symm
  have hSndCongr : ∀ (f g : StackOver.Hom U_S U) (_ : f = g)
      (hf : IsProperMorphismDMStacks hUS hU f) (hg : IsProperMorphismDMStacks hUS hU g),
      chowProperPushforward K (a + 1) hUS hU f hf αUS =
        chowProperPushforward K (a + 1) hUS hU g hg αUS := by
    intro f g e _ _; subst e; rfl
  refine hPush₂.trans ?_
  refine (hSndCongr _ _ hSndEq.symm
    (dmStackProperComposition hUS hP₂ hU e₂ _ he₂Prop hSnd₂Prop)
    (dmStackProperComposition hUS hP₁ hU e₁ _ he₁Prop hSnd₁Prop)).trans ?_
  exact hPush₁.symm

end HodgeAtoms.Stack
