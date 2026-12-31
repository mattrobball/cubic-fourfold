module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.algebraic_space_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_square_proper.base_conditions.quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_square_proper.base_conditions.locally_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_separated
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.stack_points_equivalence_homeomorph
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.representation_intertwines
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Properness of a morphism of algebraic spaces passes to its associated stack morphism. -/
@[blueprint "generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.proper_stack_morphism"]
theorem properAlgSpaceMap_inducesProperStackMorphism {K : Type u} [Field K]
    (XAlg M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (p_alg : XAlg ⟶ M)
    (hp : IsProperAlgSpaceMap (X := XAlg.left) (Y := M.left) p_alg.left.hom) :
    ∃ (pStack : StackOver.Hom (StackOver.ofAlgSpace XAlg) (StackOver.ofAlgSpace M)),
      pStack.left = HodgeAtoms.Stack.ofPresheafHom p_alg.left.hom ∧
      ∀ (hX_good : IsDeligneMumford (StackOver.ofAlgSpace XAlg).X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace XAlg) ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace XAlg)),
        IsProperMorphismDMStacks hX_good hM pStack := by
  classical
  let p_left : StackInGroupoids.Hom (StackOver.ofAlgSpace XAlg).X (StackOver.ofAlgSpace M).X :=
    HodgeAtoms.Stack.ofPresheafHom p_alg.left.hom
  let pStack : StackOver.Hom (StackOver.ofAlgSpace XAlg) (StackOver.ofAlgSpace M) :=
    StackOver.Hom.mk' p_left (fun T x => by
      have hw : p_alg.left.hom ≫ M.hom.hom = XAlg.hom.hom :=
        congrArg (fun f => f.hom) (Over.w p_alg)
      exact congrArg (fun α : XAlg.left.obj ⟶ yoneda.obj (Spec (CommRingCat.of K)) =>
        α.app (op T) (pt XAlg.left.obj x)) hw)
  refine ⟨pStack, rfl, fun hX_good => ?_⟩
  let _ : ∀ A : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points A) :=
    dmFiniteTypeProperStacks.pointsTopology
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun T t V hOpen hCompact =>
      (coarseSquare_proper_baseConditions_quasiCompact XAlg M hX_good hM pStack T t).isCompact_preimage_of_isOpen
        hOpen hCompact
  · exact coarseSquare_proper_baseConditions_locallyFiniteType XAlg M hX_good hM pStack
  · have hDiag := Classical.choose_spec
      ((twoFibreProduct_universal.{u, u + 1} pStack.left pStack.left
        (StackOver.ofAlgSpace XAlg).X.toSchPseudofunctor).1
        (𝟙 _) (𝟙 _) (Iso.refl _))
    obtain ⟨eA, eB, he⟩ := hDiag
    rw [Iso.refl_hom, Category.comp_id] at he
    exact ⟨relativeStackDiagonal.{u, u + 1} pStack.left, eA, eB, he,
      coarseMap_separated hX_good.2.1 M pStack⟩
  · -- Condition (4): universal closedness from `hp : IsProperAlgSpaceMap p_alg.left.hom`.
    intro T t
    let g : yoneda.obj T ⟶ M.left.obj := homOfStrongTrans t
    have hProp : IsProperHom (pullback.snd p_alg.left.hom g) := hp.pullback_snd T g
    have hClosed : IsClosedMap (Points.map (pullback.snd p_alg.left.hom g)) :=
      isClosedMap_of_isUniversallyClosedHom _ hProp.2.2
    let P : SchemePresheaf.{u} := pullback p_alg.left.hom g
    have hP : IsAlgebraicSpace P :=
      isAlgebraicSpace_pullback p_alg.left.hom g XAlg.left.property
        (IsAlgebraicSpace.yoneda_obj T) M.left.property
    let P_alg : AlgSpace.{u} := ⟨P, hP⟩
    -- Build `R : SpaceRep pStack.left t` with `R.space = P` and `R.toBase = pullback.snd`.
    have sub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
        (A B : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))) (a b : A ⟶ B),
        a = b := fun _ _ _ _ a b => Subsingleton.elim a b
    let isoEq : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
        {A B : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))},
        pt F A = pt F B → (A ≅ B) :=
      fun F S _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F S _ _ _ _, sub F S _ _ _ _⟩
    have hφ_eq : homOfStrongTrans pStack.left = p_alg.left.hom := by ext b x; rfl
    have hpb : IsPullback (pullback.fst p_alg.left.hom g) (pullback.snd p_alg.left.hom g)
        (homOfStrongTrans pStack.left) (homOfStrongTrans t) := by
      simpa [hφ_eq] using IsPullback.of_hasPullback p_alg.left.hom g
    have hb := fun b => (Types.isPullback_iff _ _ _ _).1 (hpb.app b)
    have hc : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b),
        (homOfStrongTrans pStack.left).app b ((pullback.fst p_alg.left.hom g).app b z) =
          (homOfStrongTrans t).app b ((pullback.snd p_alg.left.hom g).app b z) :=
      fun b z => ConcreteCategory.congr_hom (hb b).1 z
    have cpsub : ∀ {b : Scheme.{u}ᵒᵖ}
        {x y : CategoricalPullback (p_left.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
        (a b' : x ⟶ y), a = b' := fun {b} {_ _} _ _ =>
      CategoricalPullback.hom_ext (sub XAlg.left.obj b.unop _ _ _ _)
        (sub (yoneda.obj T) b.unop _ _ _ _)
    let mk : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, F.obj b →
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ :=
      fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
    let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
        CategoricalPullback (p_left.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun z => ⟨mk ((pullback.fst p_alg.left.hom g).app b (pt _ (T := b.unop) z)),
          mk ((pullback.snd p_alg.left.hom g).app b (pt _ (T := b.unop) z)),
          isoEq M.left.obj b.unop (hc b (pt _ (T := b.unop) z))⟩
        map := fun {z z'} k =>
          { fst := homOfEq XAlg.left.obj (T := b.unop)
              (congrArg ((pullback.fst p_alg.left.hom g).app b) (hom_eq _ k))
            snd := homOfEq (yoneda.obj T) (T := b.unop)
              (congrArg ((pullback.snd p_alg.left.hom g).app b) (hom_eq _ k))
            w := sub M.left.obj b.unop _ _ _ _ }
        map_id := fun _ => cpsub _ _
        map_comp := fun _ _ => cpsub _ _ }
    let R : SpaceRep p_left t :=
      { space := P
        isAlgebraicSpace := hP
        equiv := E
        isEquivalence := fun b =>
          { faithful := ⟨fun _ => sub _ b.unop _ _ _ _⟩
            full := ⟨fun k => ⟨homOfEq _ (T := b.unop)
              ((hb b).2.1 _ _ ⟨hom_eq XAlg.left.obj k.fst, hom_eq (yoneda.obj T) k.snd⟩),
              cpsub _ _⟩⟩
            essSurj := ⟨fun c => by
              obtain ⟨x, hx₁, hx₂⟩ := (hb b).2.2 (pt XAlg.left.obj (T := b.unop) c.fst)
                (pt (yoneda.obj T) (T := b.unop) c.snd) (hom_eq M.left.obj c.iso.hom)
              exact ⟨mk x, ⟨CategoricalPullback.mkIso (isoEq XAlg.left.obj b.unop hx₁)
                (isoEq (yoneda.obj T) b.unop hx₂) (sub M.left.obj b.unop _ _ _ _)⟩⟩⟩ }
        naturality := fun {b b'} u => NatIso.ofComponents
          (fun z => CategoricalPullback.mkIso
            (isoEq XAlg.left.obj b'.unop
              (NatTrans.naturality_apply (pullback.fst p_alg.left.hom g) u (pt _ (T := b.unop) z)))
            (isoEq (yoneda.obj T) b'.unop
              (NatTrans.naturality_apply (pullback.snd p_alg.left.hom g) u (pt _ (T := b.unop) z)))
            (sub M.left.obj b'.unop _ _ _ _))
          (fun _ => cpsub _ _) }
    have hR_toBase : R.toBase = pullback.snd p_alg.left.hom g := by
      ext b x; rfl
    -- Transport `hClosed` across `points_space_agreement_homeomorph` to `stackPointsMap (ofPresheafHom R.toBase)`.
    obtain ⟨eP, heP⟩ := points_space_agreement_homeomorph P_alg
    obtain ⟨eT, heT⟩ := points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)
    have hQA_eq : stackPointsMap (X := ofAlgSpace P_alg) (Y := schemeStack T)
          (ofPresheafHom R.toBase :
            StackInGroupoids.Hom (ofAlgSpace P_alg) (schemeStack T)) =
        (⇑eT) ∘ Points.map (pullback.snd p_alg.left.hom g) ∘ (⇑eP.symm) := by
      funext x
      induction x using Quot.ind with
      | _ a =>
        rcases a with ⟨S, hS, ⟨⟨s⟩⟩⟩
        have h1 : eP.symm (Quot.mk _ ⟨S, hS, (⟨⟨s⟩⟩ : ULift.{u + 1} (Discrete (P_alg.obj.obj (op S))))⟩) =
            Points.mk ⟨S, hS, s⟩ :=
          eP.symm_apply_eq.mpr (heP ⟨S, hS, s⟩).symm
        have hpm : Points.map (pullback.snd p_alg.left.hom g) (Points.mk ⟨S, hS, s⟩) =
            Points.mk ⟨S, hS, (pullback.snd p_alg.left.hom g).app (op S) s⟩ :=
          Points.map_mk (pullback.snd p_alg.left.hom g) ⟨S, hS, s⟩
        have h2 := heT ⟨S, hS, (pullback.snd p_alg.left.hom g).app (op S) s⟩
        have h3 := stackPointsMap_mk (X := ofAlgSpace P_alg) (Y := schemeStack T)
          (ofPresheafHom R.toBase : StackInGroupoids.Hom (ofAlgSpace P_alg) (schemeStack T))
          S hS ⟨⟨s⟩⟩
        have h3' : stackPointsMap (X := ofAlgSpace P_alg) (Y := schemeStack T)
            (ofPresheafHom R.toBase : StackInGroupoids.Hom (ofAlgSpace P_alg) (schemeStack T))
            (Quot.mk _ ⟨S, hS, (⟨⟨s⟩⟩ : ULift.{u + 1} (Discrete (P_alg.obj.obj (op S))))⟩) =
            Quot.mk _ ⟨S, hS,
              (⟨⟨(pullback.snd p_alg.left.hom g).app (op S) s⟩⟩ :
                ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op S))))⟩ :=
          h3
        exact h3'.trans (h2.symm.trans (congrArg eT (hpm.symm.trans
          (congrArg (Points.map (pullback.snd p_alg.left.hom g)) h1.symm))))
    have hQA : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace P_alg))
        (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
        (stackPointsMap (X := ofAlgSpace P_alg) (Y := schemeStack T)
          (ofPresheafHom R.toBase :
            StackInGroupoids.Hom (ofAlgSpace P_alg) (schemeStack T))) := by
      rw [hQA_eq]
      exact eT.isClosedMap.comp (hClosed.comp eP.symm.isClosedMap)
    -- Transport from `ofAlgSpace P_alg` to `twoFibreProductStack pStack.left t`.
    obtain ⟨he, hhe⟩ := closedStackPointsEquivalenceHomeomorph
      (X := ofAlgSpace P_alg)
      (Y := twoFibreProductStack pStack.left t)
      (R.bicategoricalEquivalence.hom :
        StackInGroupoids.Hom (ofAlgSpace P_alg) (twoFibreProductStack pStack.left t))
      (R.bicategoricalEquivalence.inv :
        StackInGroupoids.Hom (twoFibreProductStack pStack.left t) (ofAlgSpace P_alg))
      ⟨R.bicategoricalEquivalence.unit.symm⟩
      ⟨R.bicategoricalEquivalence.counit⟩
    have hcompEq := closedRepresentationIntertwines R
    have hchoose : Classical.choose (stackPoints_map_continuous
          (X := twoFibreProductStack pStack.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pStack.left t)) =
        stackPointsMap (X := twoFibreProductStack pStack.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pStack.left t) := by
      funext x
      induction x using Quot.ind with
      | _ a =>
        rcases a with ⟨S, hS, a⟩
        exact ((Classical.choose_spec (stackPoints_map_continuous
          (X := twoFibreProductStack pStack.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pStack.left t))).2 ⟨S, hS, a⟩).trans
          (stackPointsMap_mk (X := twoFibreProductStack pStack.left t) (Y := schemeStack T)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pStack.left t) S hS a).symm
    have hpT : Classical.choose (points_map_continuous
          (X := twoFibreProductStack pStack.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pStack.left t)) =
        stackPointsMap (X := twoFibreProductStack pStack.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pStack.left t) :=
      (pointsMaps_choose_eq (X := twoFibreProductStack pStack.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pStack.left t)).trans hchoose
    have hφeq : stackPointsMap (X := twoFibreProductStack pStack.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pStack.left t) =
        stackPointsMap (X := ofAlgSpace P_alg) (Y := schemeStack T)
          (ofPresheafHom R.toBase :
            StackInGroupoids.Hom (ofAlgSpace P_alg) (schemeStack T)) ∘
          (⇑he.symm) := by
      funext x
      have h := congrFun hcompEq (he.symm x)
      erw [← hhe] at h
      change stackPointsMap (X := twoFibreProductStack pStack.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pStack.left t) (he (he.symm x)) =
        stackPointsMap (X := ofAlgSpace P_alg) (Y := schemeStack T)
          (ofPresheafHom R.toBase :
            StackInGroupoids.Hom (ofAlgSpace P_alg) (schemeStack T)) (he.symm x) at h
      rw [he.apply_symm_apply] at h
      exact h
    change @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) _
    dsimp only
    erw [hpT, hφeq]
    exact hQA.comp he.symm.isClosedMap

end HodgeAtoms.Stack
