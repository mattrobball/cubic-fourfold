module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.disjoint_specialization
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_id
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_eq_of_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties

/-!
# Pushing the class of an integral closed substack along a closed immersion
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A proper morphism of integral closed substacks with dense image on points has a coarse
degree. -/
theorem exists_hasCoarseDegree_of_dense {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))} {W : IntegralClosedSubstack X}
    {V : IntegralClosedSubstack Y} (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hp : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X W)
      (closedSubstack_inherits_stack_properties Y V) q)
    (hd : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    ∃ d : ℕ, HasCoarseDegree W V q d := by
  let D := compatibleDenseAffineOpens W V q hp hd
  let U := Classical.choose D
  let Wd := Classical.choose (Classical.choose_spec D)
  let g : U ⟶ Wd := Classical.choose (Classical.choose_spec (Classical.choose_spec D))
  have hU : AlgebraicGeometry.IsIntegral U :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).1
  have hWd : AlgebraicGeometry.IsIntegral Wd :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.1
  have hg : IsDominant g :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.2.1
  obtain ⟨_, _, _, f, jA, jB, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))
  let := hU
  let := hWd
  let := hg
  let : Algebra Wd.functionField U.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  exact ⟨Module.finrank Wd.functionField U.functionField, U, Wd, g, hU, hWd, hg, f, jA, jB,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rfl⟩

/-- A closed immersion carries an integral closed substack isomorphically onto the integral closed
substack in the image, and pushforward carries the class of the first to the class of the second. -/
theorem chowProperPushforward_closedImmersion_integralClass {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (hf : IsClosedImmersion f.left)
    (hfp : IsProperMorphismDMStacks hX hY f)
    (I : IntegralClosedSubstack X) (k : ℤ)
    (hI : I.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) :
    ∃ (V : IntegralClosedSubstack Y)
      (_ : V.dimension = WithBot.some (Int.toNat k : ℕ∞))
      (e : StackOver.Hom (I.W.toStackOver X) (V.W.toStackOver Y)),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (((show I.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          e.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show I.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (I.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from f.left)) ∧
      chowProperPushforward K k hX hY f hfp (closedSubstackFundamentalChowClass X hX I.W k) =
        closedSubstackFundamentalChowClass Y hY V.W k := by
  classical
  -- The image substack `S` of `I` in `Y`.
  let g : StackOver.Hom (I.W.toStackOver X) Y :=
    @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of K)))) _
      (I.W.toStackOver X).toOver X.toOver Y.toOver (I.W.inclusionOver X) f
  have hg : IsClosedImmersion g.left :=
    closedImmersionCompositionOnStacks (I.W.inclusionOver X).left f.left I.W.isClosedImmersion hf
  obtain ⟨S, e, he, heg, hS⟩ := closedSubstack_of_stackClosedImmersion g hg
  obtain ⟨V, r, d, hrproper, hriso, hrdense, hdeg, hpush, -⟩ :=
    cyclePushforward_single_spec hX hY f hfp k ⟨I, hI⟩
  have hegl : Nonempty
      (((show I.W.toStack.toSchPseudofunctor ⟶ S.toStack.toSchPseudofunctor from e.left) ≫
          (show S.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (S.inclusionOver Y).left)) ≅
        (show I.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (I.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from f.left)) :=
    ⟨eqToIso (congrArg (fun m : StackOver.Hom (I.W.toStackOver X) Y => m.left) heg)⟩
  have hVS : V.W = S := by
    refine le_antisymm (reducedImage_le_of_closedSubstack I f V r hriso hrdense S e hegl) ?_
    refine ClosedSubstack.le_iff.mpr fun T z hz => ?_
    obtain ⟨y, ⟨m⟩⟩ := (hS T.as.unop z).mp hz
    have hincl := ((V.W.inclusionOver Y).left.app T).toFunctor.obj
      ((r.left.app T).toFunctor.obj y)
    have n : ((V.W.inclusionOver Y).left.app T).toFunctor.obj ((r.left.app T).toFunctor.obj y) ≅
        (g.left.app T).toFunctor.obj y := by
      have natIsoAt : ((show I.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            r.left ≫ (V.W.inclusionOver Y).left) ≅
          (show I.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (I.W.inclusionOver X).left ≫ f.left)) := hriso.some
      exact ⟨(natIsoAt.hom.as.app T).toNatTrans.app y,
        (natIsoAt.inv.as.app T).toNatTrans.app y,
        congrArg (fun m => (m.as.app T).toNatTrans.app y) natIsoAt.hom_inv_id,
        congrArg (fun m => (m.as.app T).toNatTrans.app y) natIsoAt.inv_hom_id⟩
    haveI : (V.W.objects.prop T).IsClosedUnderIsomorphisms :=
      V.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    exact (V.W.objects.prop T).prop_of_iso (n ≪≫ m) ((r.left.app T).toFunctor.obj y).property
  subst hVS
  -- The corestriction `e` is an equivalence, with a quasi-inverse `e'`.
  obtain ⟨e', he', ⟨ε'⟩, ⟨ε⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  have hI' := closedSubstack_inherits_stack_properties X I
  have hV' := closedSubstack_inherits_stack_properties Y V
  have heproper : IsProperMorphismDMStacks hI' hV' e :=
    (equiv_isProper_flat_pureDimensionZero hI' hV' e he).1
  have he'proper : IsProperMorphismDMStacks hV' hI' e' :=
    (equiv_isProper_flat_pureDimensionZero hV' hI' e' he').1
  have hidproper : IsProperMorphismDMStacks hI' hI' (𝟙 (I.W.toStackOver X).toOver) :=
    (equiv_isProper_flat_pureDimensionZero hI' hI' (𝟙 (I.W.toStackOver X).toOver)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _)).1
  have hdense : ∀ {X₁ Y₁ : StackOver (Spec (CommRingCat.of K))}
      {W₁ : IntegralClosedSubstack X₁} {V₁ : IntegralClosedSubstack Y₁}
      (q : StackOver.Hom (W₁.W.toStackOver X₁) (V₁.W.toStackOver Y₁))
      (_ : q.left.IsFiberwiseEquiv),
      @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
        {y | ∃ a : StackFieldPoint W₁.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    intro X₁ Y₁ W₁ V₁ q hq
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V₁.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_forall fun p => subset_closure ?_
    induction p using Quot.ind with
    | mk b =>
      have hq' := (StackInGroupoids.Hom.isFiberwiseEquiv_iff q.left).1 hq b.S
      haveI := hq'.essSurj
      refine ⟨⟨b.S, b.isSpecOfField, (q.left.app ⟨op b.S⟩).toFunctor.objPreimage b.x⟩, ?_⟩
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (V₁.W.toStack.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso
        ((q.left.app ⟨op b.S⟩).toFunctor.objObjPreimageIso b.x).symm
  obtain ⟨de, hde⟩ := exists_hasCoarseDegree_of_dense (W := I) (V := V) e heproper (hdense e he)
  obtain ⟨de', hde'⟩ := exists_hasCoarseDegree_of_dense (W := V) (V := I) e' he'proper
    (hdense e' he')
  obtain ⟨did, hdid⟩ := exists_hasCoarseDegree_of_dense (W := I) (V := I)
    (𝟙 (I.W.toStackOver X).toOver) hidproper (hdense (W₁ := I) (V₁ := I) _
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _))
  have hc : did = 1 := HasCoarseDegree.eq_one_of_comp_inclusion
    ⟨λ_ _⟩ hdid
  have hmul : did = de * de' := by
    refine HasCoarseDegree.comp (W := I) (V := V) (U := I) (r := e) (s := e')
      (t := 𝟙 (I.W.toStackOver X).toOver) ?_ hde hde' hdid
    refine ⟨?_⟩
    have εB : ((show I.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          e.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ I.W.toStack.toSchPseudofunctor from
          e'.left)) ≅ 𝟙 _ :=
      { hom := ε.hom, inv := ε.inv,
        hom_inv_id := ε.hom_inv_id, inv_hom_id := ε.inv_hom_id }
    exact (εB ▷ᵢ ((I.W.inclusionOver X).left)).symm ≪≫ α_ _ _ _
  have hde1 : de = 1 := Nat.eq_one_of_mul_eq_one_right (hmul.symm.trans hc)
  have hdde : d = de := by
    refine HasCoarseDegree.unique (q := r) (q' := e) ?_ hdeg hde
    exact ⟨hriso.some ≪≫ hegl.some.symm⟩
  have hstab : genericStabilizerOrder Y V = genericStabilizerOrder X I := by
    refine genericStabilizerOrder_eq_of_equiv I V e e' he he' ?_
    letI : Category (Pseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor
        Y.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    exact ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε' _⟩
  have hdim : V.dimension = WithBot.some (Int.toNat k : ℕ∞) :=
    (le_antisymm (image_dimension_le I V e heproper (hdense e he))
      (image_dimension_le V I e' he'proper (hdense e' he'))).trans hI.1
  refine ⟨V, hdim, e, he, hegl, ?_⟩
  have hcyc : cyclePushforward hX hY f hfp k (Finsupp.single ⟨I, hI⟩ 1) =
      Finsupp.single ⟨V, hdim, hI.2⟩ 1 := by
    rw [hpush ⟨hdim, hI.2⟩, hdde, hde1, hstab]
    congr 1
    rw [Nat.cast_one, one_mul, div_self]
    exact_mod_cast (genericStabilizerOrder_pos X I).ne'
  rw [closedSubstackFundamentalChowClass_eq_quotient_single hX I k hI,
    closedSubstackFundamentalChowClass_eq_quotient_single hY V k ⟨hdim, hI.2⟩,
    chowProperPushforward_cycleClass hX hY f hfp k, hcyc]

end HodgeAtoms.Stack
