module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.has_flat_pullback_length_ne_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient_eq_coarse_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_degree_stabilizer_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_fibre_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_residue_degree_sum

import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_branch_dimension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- A fibre point of the atlas pullback chart assigned to an inverse-image
component `Z` lies over the generic point of `Z` and, through the chart
compatibilities, over the generic point of `T`; hence the reduced image
of `Z` under the second projection is `T` and `Z` has dimension `l`. -/
@[blueprint "stack_flat_proper_atlas_branch_reduced_image"]
theorem flatProperAtlasBranchReducedImage {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (hT : IsInverseImageComponent g V T.1)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (ha : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (x0 : f.fiber a) (hx0 : branch x0 = Z) :
    Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 ∧
      Z.1.dimension = WithBot.some (Int.toNat l : ℕ∞) := by
  classical
  have hpt_ofScheme : ∀ {G : StackInGroupoids.{u}} {S : Scheme.{u}}
      (m : (schemeStack S).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor) (s : S),
      dmFiniteTypeProperStacks.pointOfScheme G S m s =
      (show dmFiniteTypeProperStacks.points G from
        Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (m.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
            ⟨⟨S.fromSpecResidueField s⟩⟩⟩) := by
    intro G S m s
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapId _)).app _ ≪≫
      (Cat.Hom.toNatIso (m.naturality (S.fromSpecResidueField s).op.toLoc)).symm.app ⟨⟨𝟙 S⟩⟩ ≪≫
      (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapId _)).symm.app _
  have hcoh : ∀ {Q R : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Q R)
      (U : Scheme.{u}) (g : StackInGroupoids.Hom (schemeStack U) Q) (y : U),
      stackPointsMap φ (dmFiniteTypeProperStacks.pointOfScheme Q U g y) =
        dmFiniteTypeProperStacks.pointOfScheme R U (g.vcomp φ) y := by
    intro Q R φ U g y
    have hstk : stackPointsMap φ (dmFiniteTypeProperStacks.pointOfScheme Q U g y) =
        Quot.mk _ ⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (φ.app (.mk (op (Spec (U.residueField y))))).toFunctor.obj
            ((Q.toSchPseudofunctor.map (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
              ((g.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩))⟩ :=
      stackPointsMap_mk φ _ _ _
    rw [hstk]
    refine Quot.sound ⟨Spec (U.residueField y),
      ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (R.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField y)))))).app _ ≪≫
      (Cat.Hom.toNatIso (φ.naturality (U.fromSpecResidueField y).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (R.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField y)))))).symm.app _
  have hid : ∀ {R : StackInGroupoids.{u}} (U : Scheme.{u})
      (ψ : StackInGroupoids.Hom (schemeStack U) R) (y : U),
      dmFiniteTypeProperStacks.pointOfScheme R U
          ((Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor).vcomp ψ) y =
        dmFiniteTypeProperStacks.pointOfScheme R U ψ y := by
    intro R U ψ y
    rw [hpt_ofScheme, hpt_ofScheme]
    rfl
  have hpointsMap : ∀ {B : Scheme.{u}} {Y : StackOver B} (W : ClosedSubstack Y.X)
      (U : Scheme.{u}) (g : StackInGroupoids.Hom (schemeStack U) W.toStack) (y : U),
      W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.toStack U g y) =
        dmFiniteTypeProperStacks.pointOfScheme Y.X U (g.vcomp (W.inclusionOver Y).left) y := by
    intro B Y W U g y
    rw [hpt_ofScheme, hpt_ofScheme]
    rfl
  have hpointsMap_eq : ∀ {B : Scheme.{u}} {Y : StackOver B} (W : ClosedSubstack Y.X),
      W.pointsMap = stackPointsMap (W.inclusionOver Y).left := by
    intro B Y W
    funext q
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, x⟩ := a
      have h1 : W.pointsMap (Quot.mk _ ⟨S, hS, x⟩) = Quot.mk _ ⟨S, hS, x.obj⟩ := rfl
      exact h1.trans (stackPointsMap_mk (W.inclusionOver Y).left S hS x).symm
  have hpt2gen : ∀ (b : C), dmFiniteTypeProperStacks.pointOfScheme Y'.X C
        ((HodgeAtoms.schemeStackMap f).vcomp rA) b =
      dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA (f b) := by
    intro b
    simp only [dmFiniteTypeProperStacks_pointOfScheme, HodgeAtoms.schemeStackMap_def]
    exact StackPoints.ofScheme_precomp rA f b
  obtain ⟨SA, tA, sA, hsAgen, hsAeq⟩ := ha
  have hsAeq' : dmFiniteTypeProperStacks.pointOfScheme Y'.X SA
        (tA.vcomp (T.1.W.inclusionOver Y').left) sA =
      dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a := hsAeq
  have hbranchZ := hbranch x0
  rw [hx0] at hbranchZ
  obtain ⟨SC, tC, sC, hsCgen, hsCeq⟩ := hbranchZ
  have hsCeq' : dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X SC
        (tC.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) sC =
      dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
        (f.fiberι a x0) := hsCeq
  have hfc : f (f.fiberι a x0) = a := (f.fiberHomeo a x0).2
  obtain ⟨eComm⟩ := hcomm
  have hkey : stackPointsMap (StackOver.twoFibreProductSnd p g).left
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x0)) =
      dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a := by
    have hcomp := congrFun (stackPointsMap_comp_of_iso rC
      (StackOver.twoFibreProductSnd p g).left ((HodgeAtoms.schemeStackMap f).vcomp rA) eComm)
      (dmFiniteTypeProperStacks.pointOfScheme (schemeStack C) C
        (Pseudofunctor.StrongTrans.id (schemeStack C).toSchPseudofunctor) (f.fiberι a x0))
    simp only [Function.comp_apply] at hcomp
    rw [hcoh rC C (Pseudofunctor.StrongTrans.id (schemeStack C).toSchPseudofunctor)
        (f.fiberι a x0), hid C rC (f.fiberι a x0)] at hcomp
    have hcomp2 : stackPointsMap ((HodgeAtoms.schemeStackMap f).vcomp rA)
        (dmFiniteTypeProperStacks.pointOfScheme (schemeStack C) C
          (Pseudofunctor.StrongTrans.id (schemeStack C).toSchPseudofunctor) (f.fiberι a x0)) =
        dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a :=
      (hcoh ((HodgeAtoms.schemeStackMap f).vcomp rA) C
        (Pseudofunctor.StrongTrans.id (schemeStack C).toSchPseudofunctor) (f.fiberι a x0)).trans
        ((hid C ((HodgeAtoms.schemeStackMap f).vcomp rA) (f.fiberι a x0)).trans
          ((hpt2gen (f.fiberι a x0)).trans
            (congrArg (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA) hfc)))
    exact hcomp.trans hcomp2
  set VZ := Classical.choose (reducedImageFactorization hX' hY'
    (StackOver.twoFibreProductSnd p g) hp' Z.1) with hVZdef
  obtain ⟨hWZ, hVZp, factor, _hfacP, hfacComm, hfacDense⟩ :=
    Classical.choose_spec (reducedImageFactorization hX' hY'
      (StackOver.twoFibreProductSnd p g) hp' Z.1)
  obtain ⟨eFac⟩ := hfacComm
  obtain ⟨φpts, hφcont, hφmk⟩ := exists_continuous_points_map_mk factor.left
  have hφeq : φpts = stackPointsMap factor.left := by
    funext q
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, y⟩ := a
      exact (hφmk ⟨S, hS, y⟩).trans (stackPointsMap_mk factor.left S hS y).symm
  set ηZ : dmFiniteTypeProperStacks.points Z.1.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack SC tC sC with hηZdef
  set ηVZ : dmFiniteTypeProperStacks.points VZ.W.toStack := φpts ηZ with hηVZdef
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points VZ.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology VZ.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y'.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y'.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (VZ.W.toStackOver Y').toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (Z.1.W.toStackOver (StackOver.twoFibreProduct p g)).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hgenVZ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology VZ.W.toStack)
      ηVZ Set.univ := by
    have hdensec : @closure _ (dmFiniteTypeProperStacks.pointsTopology
        (VZ.W.toStackOver Y').toOver.left) (φpts '' Set.univ) = Set.univ := by
      have hEq : φpts '' Set.univ =
          {y | ∃ a : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points VZ.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
        ext y
        constructor
        · rintro ⟨q, -, rfl⟩
          obtain ⟨a, rfl⟩ := Quot.exists_rep q
          exact ⟨a, hφmk a⟩
        · rintro ⟨a, rfl⟩
          exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, Set.mem_univ _, hφmk a⟩
      rw [hEq]
      exact hfacDense.closure_eq
    exact hdensec ▸ hsCgen.image hφcont
  have himg_pt : VZ.W.pointsMap ηVZ = T.1.W.pointsMap
        (dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack SA tA sA) := by
    have hcompFac := congrFun (stackPointsMap_comp_of_iso factor.left (VZ.W.inclusionOver Y').left
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (StackOver.twoFibreProductSnd p g).left) eFac) ηZ
    have hcompIncl := congrFun (stackPointsMap_comp_of_iso
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      (StackOver.twoFibreProductSnd p g).left
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (StackOver.twoFibreProductSnd p g).left) (Iso.refl _)) ηZ
    simp only [Function.comp_apply] at hcompFac hcompIncl
    have h1 : VZ.W.pointsMap ηVZ =
        stackPointsMap (StackOver.twoFibreProductSnd p g).left
          (stackPointsMap (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left ηZ) := by
      rw [hηVZdef, hφeq, hpointsMap_eq]
      exact hcompFac.trans hcompIncl.symm
    exact h1.trans ((congrArg _ ((congrArg _ hηZdef).trans
      (hcoh (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left SC tC sC))).trans
      ((congrArg _ hsCeq').trans (hkey.trans
        (hsAeq'.symm.trans (hpointsMap T.1.W SA tA sA).symm))))
  have hle : ∀ {V1 V2 : IntegralClosedSubstack Y'}
      {η1 : dmFiniteTypeProperStacks.points V1.W.toStack}
      {η2 : dmFiniteTypeProperStacks.points V2.W.toStack},
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V1.W.toStack) η1 Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V2.W.toStack) η2 Set.univ →
      V1.W.pointsMap η1 = V2.W.pointsMap η2 → V1.W ≤ V2.W := by
    intro V1 V2 η1 η2 hgen1 hgen2 heq
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V1.W.toStack
    rw [ClosedSubstack.le_iff]
    intro Tloc y hy
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V1 (V1.W.inclusionOver Y').left V2.W
      (fun a => ?_) Tloc ⟨y, hy⟩
    have hcont : Continuous V1.W.pointsMap := V1.W.pointsMap_embedding.continuous
    have hqa : (show dmFiniteTypeProperStacks.points V1.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ closure ({η1} : Set _) := by
      rw [hgen1]; exact Set.mem_univ _
    have hmem1 : V1.W.pointsMap (show dmFiniteTypeProperStacks.points V1.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ closure ({V1.W.pointsMap η1} : Set _) := by
      have h := image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hqa)
      rwa [Set.image_singleton] at h
    rw [heq] at hmem1
    have hsub : closure ({V2.W.pointsMap η2} :
        Set (dmFiniteTypeProperStacks.points Y'.X)) ⊆ Set.range V2.W.pointsMap :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨η2, rfl⟩)
        V2.W.pointsMap_isClosed_range
    obtain ⟨qb, hqb⟩ := hsub hmem1
    obtain ⟨b, hb⟩ := Quot.exists_rep qb
    have hmk1 : V1.W.pointsMap (show dmFiniteTypeProperStacks.points V1.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        (show dmFiniteTypeProperStacks.points Y'.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) := rfl
    have hmk2 : V2.W.pointsMap qb =
        (show dmFiniteTypeProperStacks.points Y'.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) := by
      rw [← hb]; rfl
    exact ClosedSubstack.mem_of_points_eq V2.W ⟨a.S, a.isSpecOfField, a.x.obj⟩
      ⟨b.S, b.isSpecOfField, b.x.obj⟩ (hmk1.symm.trans (hqb.symm.trans hmk2)) b.x.property
  have himg : Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 := by
    rw [← hVZdef]
    exact integralClosedSubstack_eq_of_W_eq (le_antisymm
      (hle hgenVZ hsAgen himg_pt)
      (hle hsAgen hgenVZ himg_pt.symm))
  refine ⟨himg, ?_⟩
  exact flatProperAtlasBranchDimension hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
    k l W T V hV hT Z himg

end HodgeAtoms.Stack
