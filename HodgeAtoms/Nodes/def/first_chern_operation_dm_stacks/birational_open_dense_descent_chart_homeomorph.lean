module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Maps.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.birational_chart_injective
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.birational_chart_j_open_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.stack_points_equivalence_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct

namespace HodgeAtoms.Stack

universe u

/-- A fibrewise equivalence over a representable open immersion identifies the corresponding
open subspace of points with the open chart's point range. -/
@[blueprint "birational_open_dense_descent_chart_homeomorph"]
theorem birationalOpenDenseDescent_chartHomeomorph
    {X Y V : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y)
    (j : StackInGroupoids.Hom V Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor j)
    (hEq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ j).app ⟨b⟩).toFunctor.IsEquivalence)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (jPts : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hjPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t j) s) :
    ∃ O : Set (dmFiniteTypeProperStacks.points X),
      O = fPts ⁻¹' Set.range jPts ∧
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) O ∧
      ∃ e : @Homeomorph O (Set.range jPts)
          (@instTopologicalSpaceSubtype _ _ (dmFiniteTypeProperStacks.pointsTopology X))
          (@instTopologicalSpaceSubtype _ _ (dmFiniteTypeProperStacks.pointsTopology Y)),
        ∀ x : O, (e x).val = fPts x.1 := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    dmFiniteTypeProperStacks.pointsTopology X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y) :=
    dmFiniteTypeProperStacks.pointsTopology Y
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V) :=
    dmFiniteTypeProperStacks.pointsTopology V
  have hInj := birationalChart_injective φ j hj hEq fPts hfPtsEq jPts hjPtsEq
  have hJopen := birationalChart_j_openMap j hj jPts hjPtsEq
  -- A compatible point map is the stack-points map of its morphism.
  have compat_eq : ∀ {A B : StackInGroupoids.{u}} (g : StackInGroupoids.Hom A B)
      (f : dmFiniteTypeProperStacks.points A → dmFiniteTypeProperStacks.points B)
      (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) A) (s : T),
        f (dmFiniteTypeProperStacks.pointOfScheme A T t s) =
          dmFiniteTypeProperStacks.pointOfScheme B T (Pseudofunctor.StrongTrans.vcomp t g) s),
      f = stackPointsMap g := by
    intro A B g f hf
    have hfmk : ∀ a : StackFieldPoint A.toSchPseudofunctor,
        f (Quot.mk _ a) = Quot.mk _
          ⟨a.S, a.isSpecOfField, (g.app (.mk (Opposite.op a.S))).toFunctor.obj a.x⟩ := by
      intro a
      have hspec_pt : Nonempty a.S := by
        obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
        obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
        exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
      obtain ⟨t⟩ := hspec_pt
      have h1 : (Quot.mk _ a : StackPoints A) = StackPoints.ofObj a.x t := by
        rw [StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (a.S.residueField t),
          ⟨a.S.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          a.S.fromSpecResidueField t, 𝟙 _, ⟨?_⟩⟩
        exact ((Cat.Hom.toNatIso (A.toSchPseudofunctor.mapId _)).app _).symm
      rw [h1, IntegralSubstack.points_map_ofObj g f hf, StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Spec (a.S.residueField t),
        ⟨a.S.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
        a.S.fromSpecResidueField t, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (B.toSchPseudofunctor.mapId _)).app _
    funext y
    refine Quot.ind (β := fun y' => f y' = stackPointsMap g y') ?_ y
    rintro ⟨S, hS, x⟩
    rw [hfmk, stackPointsMap_mk]
  have hfEq : fPts = stackPointsMap φ := compat_eq φ fPts hfPtsEq
  have hjEq : jPts = stackPointsMap j := compat_eq j jPts hjPtsEq
  have hrangeOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y)
      (Set.range jPts) :=
    IntegralSubstack.representableOpenImmersion_points_range_isOpen j hj jPts hjPtsEq
  have hOopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X)
      (fPts ⁻¹' Set.range jPts) := hrangeOpen.preimage hfPts
  refine ⟨fPts ⁻¹' Set.range jPts, rfl, hOopen, ?_⟩
  -- The fibre product `W = X ×_Y V`, its projections, and the homeomorphism
  -- on points induced by the fibrewise equivalence `snd`.
  let W := twoFibreProductStack φ j
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W) :=
    dmFiniteTypeProperStacks.pointsTopology W
  let fstW : StackInGroupoids.Hom W X := TauCeti.Stack.twoFiberProduct.fst φ j
  let sndW : StackInGroupoids.Hom W V := TauCeti.Stack.twoFiberProduct.snd φ j
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((sndW.app a).toFunctor).IsEquivalence := fun a => hEq a.as
  let equivW := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence sndW
  obtain ⟨eW, heW⟩ := closedStackPointsEquivalenceHomeomorph sndW equivW.inv
    ⟨equivW.unit.symm⟩ ⟨equivW.counit⟩
  have hcomp : ∀ w : dmFiniteTypeProperStacks.points W,
      fPts (stackPointsMap fstW w) = jPts (stackPointsMap sndW w) := by
    intro w
    have h1 : stackPointsMap φ ∘ stackPointsMap fstW =
        stackPointsMap (Pseudofunctor.StrongTrans.vcomp sndW j) :=
      stackPointsMap_comp_of_iso fstW φ _ (TauCeti.Stack.twoFiberProduct.iso φ j)
    have h2 : stackPointsMap j ∘ stackPointsMap sndW =
        stackPointsMap (Pseudofunctor.StrongTrans.vcomp sndW j) :=
      stackPointsMap_comp_of_iso sndW j _ (Iso.refl _)
    rw [hfEq, hjEq]
    exact (congrFun h1 w).trans (congrFun h2 w).symm
  have hcont : ∀ {A B : StackInGroupoids.{u}} (g : StackInGroupoids.Hom A B),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
        (dmFiniteTypeProperStacks.pointsTopology B) (stackPointsMap g) := by
    intro A B g
    obtain ⟨f', hf', hfield⟩ := stackPoints_map_continuous g
    have hEqf : f' = stackPointsMap g := by
      funext y
      refine Quot.ind (β := fun y' => f' y' = stackPointsMap g y') ?_ y
      intro a
      exact (hfield a).trans (stackPointsMap_mk g a.S a.isSpecOfField a.x).symm
    rw [← hEqf]
    exact hf'
  have hsndW : ∀ v : dmFiniteTypeProperStacks.points V,
      stackPointsMap sndW (eW.symm v) = v := by
    intro v
    have h : eW (eW.symm v) = v := eW.apply_symm_apply v
    rwa [heW] at h
  let e0 : (fPts ⁻¹' Set.range jPts) → Set.range jPts := fun x => ⟨fPts x.1, x.2⟩
  have hbij : Function.Bijective e0 := by
    constructor
    · intro x x' h
      have hval : fPts x.1 = fPts x'.1 := congrArg Subtype.val h
      exact Subtype.ext (hInj x.1 x'.1 x.2 x'.2 hval)
    · rintro ⟨y0, v, rfl⟩
      refine ⟨⟨stackPointsMap fstW (eW.symm v), ?_⟩, ?_⟩
      · show fPts (stackPointsMap fstW (eW.symm v)) ∈ Set.range jPts
        rw [hcomp, hsndW]
        exact ⟨v, rfl⟩
      · exact Subtype.ext (by
          show fPts (stackPointsMap fstW (eW.symm v)) = jPts v
          rw [hcomp, hsndW])
  have hopen : @IsOpenMap _ _
      (@instTopologicalSpaceSubtype _ _ (dmFiniteTypeProperStacks.pointsTopology X))
      (@instTopologicalSpaceSubtype _ _ (dmFiniteTypeProperStacks.pointsTopology Y)) e0 := by
    intro U hU
    rw [Topology.IsOpenEmbedding.isOpen_iff_image_isOpen
      (hrangeOpen.isOpenEmbedding_subtypeVal)]
    have hU' : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X)
        (Subtype.val '' U) :=
      hOopen.isOpenEmbedding_subtypeVal.isOpenMap U hU
    have hset : Subtype.val '' (e0 '' U) =
        jPts '' (stackPointsMap sndW '' (stackPointsMap fstW ⁻¹' (Subtype.val '' U))) := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩
        obtain ⟨v, hv⟩ := x.2
        have hfst : stackPointsMap fstW (eW.symm v) = x.1 := by
          apply hInj
          · rw [hcomp, hsndW]
            exact ⟨v, rfl⟩
          · exact x.2
          · rw [hcomp, hsndW]
            exact hv
        refine ⟨v, ⟨eW.symm v, ?_, hsndW v⟩, hv⟩
        show stackPointsMap fstW (eW.symm v) ∈ Subtype.val '' U
        rw [hfst]
        exact ⟨x, hxU, rfl⟩
      · rintro ⟨v, ⟨w, hwU, rfl⟩, rfl⟩
        obtain ⟨x₀, hx₀U, hx₀⟩ := hwU
        have hmem : stackPointsMap fstW w ∈ fPts ⁻¹' Set.range jPts := by
          show fPts (stackPointsMap fstW w) ∈ Set.range jPts
          rw [hcomp]
          exact ⟨stackPointsMap sndW w, rfl⟩
        have hx₀eq : (⟨stackPointsMap fstW w, hmem⟩ :
            fPts ⁻¹' Set.range jPts) = x₀ := Subtype.ext hx₀.symm
        refine ⟨e0 ⟨stackPointsMap fstW w, hmem⟩, ⟨⟨stackPointsMap fstW w, hmem⟩, ?_, rfl⟩, ?_⟩
        · rwa [hx₀eq]
        · show (e0 ⟨stackPointsMap fstW w, hmem⟩).1 = jPts (stackPointsMap sndW w)
          exact hcomp w
    rw [hset, ← heW]
    exact hJopen _ (eW.isOpenMap _ (hU'.preimage (hcont fstW)))
  have hcont0 : @Continuous _ _
      (@instTopologicalSpaceSubtype _ _ (dmFiniteTypeProperStacks.pointsTopology X))
      (@instTopologicalSpaceSubtype _ _ (dmFiniteTypeProperStacks.pointsTopology Y)) e0 :=
    Continuous.subtype_mk (hfPts.comp continuous_subtypeVal) _
  refine ⟨(Equiv.ofBijective e0 hbij).toHomeomorphOfContinuousOpen hcont0 (by
    simpa using hopen), fun x => rfl⟩

end HodgeAtoms.Stack
