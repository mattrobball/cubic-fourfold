module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_branch_dimension
import Mathlib.AlgebraicGeometry.Noetherian

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Dimension step for an atlas branch: an inverse-image component `Z` of `W`
along the flat projection `g'`, whose reduced image under the second
projection is the inverse-image component `T` of `V` along `g`, has the same
dimension `l` as `T` (flatness of `g'` and `g`, with the generic fibres in the
Cartesian square `X' = X ×_Y Y'` identified, and `W` and `V` both of
dimension `k`). -/
@[blueprint "stack_flat_proper_atlas_branch_dimension"]
theorem flatProperAtlasBranchDimension {K : Type u} [Field K]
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
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (himg : Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1) :
    Z.1.dimension = WithBot.some (Int.toNat l : ℕ∞) := by
  classical
  have hflatgen : ∀ {X0 Y0 : StackOver (Spec (CommRingCat.of K))}
      (hX0 : IsDeligneMumford X0.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X0 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X0)
      (hY0 : IsDeligneMumford Y0.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y0 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y0)
      (f : StackOver.Hom X0 Y0) (hf : IsFlatMorphismDMStacks f.left)
      (Vb : IntegralClosedSubstack Y0) (Zb : IntegralClosedSubstack X0)
      (hZb : IsInverseImageComponent f Vb Zb)
      (ηZb : dmFiniteTypeProperStacks.points Zb.W.toStack)
      (hηZb : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Zb.W.toStack)
        ηZb Set.univ),
      ∃ ηVb : dmFiniteTypeProperStacks.points Vb.W.toStack,
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Vb.W.toStack)
          ηVb Set.univ ∧
        stackPointsMap f.left (Zb.W.pointsMap ηZb) = Vb.W.pointsMap ηVb := by
    intro X0 Y0 hX0 hY0 f hf Vb Zb hZb ηZb hηZb
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Zb.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Vb.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y0.X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let φ : StackInGroupoids.Hom Zb.W.toStack Y0.X :=
      (Zb.W.inclusionOver X0).left.vcomp f.left
    have hmem : ∀ T' (z : Zb.W.toStack.toSchPseudofunctor.obj T'),
        Vb.W.objects.prop T' ((φ.app T').toFunctor.obj z) :=
      fun T' z => isContainedInInverseImage_apply hZb.1 T' z.obj z.property
    let r := Zb.W.liftOver Vb.W f hmem
    have hfac : r.left.vcomp (Vb.W.inclusionOver Y0).left = φ :=
      Vb.W.lift_comp_inclusion φ hmem
    obtain ⟨gf, hgc, hgf⟩ := exists_continuous_points_map_mk φ
    have hi' : ∀ a : StackFieldPoint Vb.W.toStack.toSchPseudofunctor,
        Vb.W.pointsMap (show dmFiniteTypeProperStacks.points Vb.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        (show dmFiniteTypeProperStacks.points Y0.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) := fun _ => rfl
    let z : dmFiniteTypeProperStacks.points Zb.W.toStack := ηZb
    have hz' : IsGenericPoint z Set.univ := hηZb
    let C := closure ({gf z} : Set (dmFiniteTypeProperStacks.points Y0.X))
    have hC : ∀ x', gf x' ∈ C := by
      intro x'
      have h := image_closure_subset_closure_image (s := {z}) hgc
      rw [Set.image_singleton, hz'.def] at h
      exact h (Set.mem_image_of_mem gf (Set.mem_univ x'))
    obtain ⟨Wb, hW⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y0 hY0 C
      isClosed_closure isIrreducible_singleton.closure
    have hZW : IsContainedInInverseImage f.left Wb.W Zb.W := by
      refine (isContainedInInverseImage_iff _ _ _).mpr fun T' x' hx' =>
        (inverseImage_prop_iff f.left Wb.W.objects T' x').mpr ?_
      exact IntegralClosedSubstack.map_mem_of_fieldPoints Zb φ Wb.W (fun a =>
        (hW ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr
          (hgf a ▸ hC (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩))) T' ⟨x', hx'⟩
    obtain ⟨⟨L, hL, a⟩, ha⟩ := Quot.exists_rep (show StackPoints Zb.W.toStack from z)
    let b := (r.left.app ⟨op L⟩).toFunctor.obj a
    have hb : b.obj = (φ.app ⟨op L⟩).toFunctor.obj a :=
      congrArg (fun ψ : StackInGroupoids.Hom Zb.W.toStack Y0.X =>
        (ψ.app ⟨op L⟩).toFunctor.obj a) hfac
    let v : dmFiniteTypeProperStacks.points Vb.W.toStack := Quot.mk _ ⟨L, hL, b⟩
    have hv : Vb.W.pointsMap v = gf z := by
      refine (hi' ⟨L, hL, b⟩).trans ?_
      refine Eq.trans ?_ ((hgf ⟨L, hL, a⟩).symm.trans (congrArg gf ha))
      exact congrArg (fun y => (Quot.mk _ ⟨L, hL, y⟩ : StackPoints Y0.X)) hb
    have hCV : C ⊆ Set.range Vb.W.pointsMap :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨v, hv⟩) Vb.W.pointsMap_isClosed_range
    have hWV : Wb.W ≤ Vb.W := by
      refine ClosedSubstack.le_iff.mpr fun T' x' hx' =>
        IntegralClosedSubstack.map_mem_of_fieldPoints Wb (Wb.W.inclusionOver Y0).left
          Vb.W (fun c => ?_) T' ⟨x', hx'⟩
      obtain ⟨q, hq⟩ := hCV ((hW ⟨c.S, c.isSpecOfField, c.x.obj⟩).mp c.x.property)
      obtain ⟨⟨S₁, hS₁, d⟩, hd⟩ := Quot.exists_rep (show StackPoints Vb.W.toStack from q)
      exact Vb.W.mem_of_points_eq ⟨c.S, c.isSpecOfField, c.x.obj⟩ ⟨S₁, hS₁, d.obj⟩
        (hq.symm.trans ((congrArg Vb.W.pointsMap hd.symm).trans (hi' ⟨S₁, hS₁, d⟩)))
        d.property
    have hZdom : ∀ (W' : ClosedSubstack Y0.X), W' ≤ Vb.W →
        Vb.W ≤ W' ∨ ¬ IsContainedInInverseImage f.left W' Zb.W :=
      fun W' hW' => flat_components_dominate hX0 hY0 f hf Vb Zb hZb W' hW'
    have hVW := (hZdom Wb.W hWV).resolve_right (fun h => h hZW)
    have hvgen : IsGenericPoint v Set.univ := by
      rw [IsGenericPoint, Vb.W.pointsMap_embedding.closure_eq_preimage_closure_image,
        Set.image_singleton, hv]
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨⟨S₁, hS₁, d⟩, hd⟩ := Quot.exists_rep (show StackPoints Vb.W.toStack from q)
      have hq : Vb.W.pointsMap q ∈ C := by
        rw [(congrArg Vb.W.pointsMap hd.symm).trans (hi' ⟨S₁, hS₁, d⟩)]
        exact (hW ⟨S₁, hS₁, d.obj⟩).mp (ClosedSubstack.le_iff.mp hVW _ _ d.property)
      exact hq
    refine ⟨v, hvgen, ?_⟩
    have hgfz : gf z = stackPointsMap φ z := by
      have h1 : gf z = gf (show StackPoints Zb.W.toStack from Quot.mk _ ⟨L, hL, a⟩) :=
        congrArg gf ha.symm
      rw [h1, hgf ⟨L, hL, a⟩, ← stackPointsMap_mk φ L hL a, ha]
    have hprobe : stackPointsMap f.left ∘ stackPointsMap (Zb.W.inclusionOver X0).left =
        stackPointsMap φ :=
      stackPointsMap_comp_of_iso _ _ _ (Iso.refl _)
    exact ((congrArg (stackPointsMap f.left)
        (congrFun (ClosedSubstack.stackPointsMap_inclusionOver X0 Zb.W) z).symm).trans
      ((congrFun hprobe z).trans (hgfz.symm.trans hv.symm)))
  have hfactor : ∀ {A0 B0 : StackOver (Spec (CommRingCat.of K))}
      {Wb : IntegralClosedSubstack A0} {Vb : IntegralClosedSubstack B0}
      (q : StackOver.Hom A0 B0)
      (factor : StackOver.Hom (Wb.W.toStackOver A0) (Vb.W.toStackOver B0))
      (hcomm : Nonempty (((show Wb.W.toStack.toSchPseudofunctor ⟶
            Vb.W.toStack.toSchPseudofunctor from factor.left) ≫
          (show Vb.W.toStack.toSchPseudofunctor ⟶ B0.X.toSchPseudofunctor from
            (Vb.W.inclusionOver B0).left)) ≅
        ((show Wb.W.toStack.toSchPseudofunctor ⟶ A0.X.toSchPseudofunctor from
            (Wb.W.inclusionOver A0).left) ≫
          (show A0.X.toSchPseudofunctor ⟶ B0.X.toSchPseudofunctor from q.left))))
      (hdense : @Dense (dmFiniteTypeProperStacks.points Vb.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology Vb.W.toStack)
        {y | ∃ a : StackFieldPoint Wb.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points Vb.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
      (η : dmFiniteTypeProperStacks.points Wb.W.toStack)
      (hη : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Wb.W.toStack)
        η Set.univ),
      ∃ η' : dmFiniteTypeProperStacks.points Vb.W.toStack,
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Vb.W.toStack)
          η' Set.univ ∧
        Vb.W.pointsMap η' = stackPointsMap q.left (Wb.W.pointsMap η) := by
    intro A0 B0 Wb Vb q factor hcomm hdense η hη
    obtain ⟨eFac⟩ := hcomm
    obtain ⟨φpts, hφcont, hφmk⟩ := exists_continuous_points_map_mk factor.left
    have hφeq : φpts = stackPointsMap factor.left := by
      funext qq
      induction qq using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, y⟩ := a
        exact (hφmk ⟨S, hS, y⟩).trans (stackPointsMap_mk factor.left S hS y).symm
    refine ⟨φpts η, ?_, ?_⟩
    · letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wb.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology _
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points Vb.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology _
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points
          (Vb.W.toStackOver B0).toOver.left) :=
        dmFiniteTypeProperStacks.pointsTopology _
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points
          (Wb.W.toStackOver A0).toOver.left) :=
        dmFiniteTypeProperStacks.pointsTopology _
      have hdensec : @closure _ (dmFiniteTypeProperStacks.pointsTopology
          (Vb.W.toStackOver B0).toOver.left) (φpts '' Set.univ) = Set.univ := by
        have hEq : φpts '' Set.univ =
            {y | ∃ a : StackFieldPoint Wb.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points Vb.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField,
                  (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
          ext y
          constructor
          · rintro ⟨qq, -, rfl⟩
            obtain ⟨a, rfl⟩ := Quot.exists_rep qq
            exact ⟨a, hφmk a⟩
          · rintro ⟨a, rfl⟩
            exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, Set.mem_univ _, hφmk a⟩
        rw [hEq]
        exact hdense.closure_eq
      exact hdensec ▸ hη.image hφcont
    · have hcompFac := congrFun (stackPointsMap_comp_of_iso factor.left
        (Vb.W.inclusionOver B0).left ((Wb.W.inclusionOver A0).left.vcomp q.left)
        eFac) η
      have hcompIncl := congrFun (stackPointsMap_comp_of_iso
        (Wb.W.inclusionOver A0).left q.left
        ((Wb.W.inclusionOver A0).left.vcomp q.left) (Iso.refl _)) η
      have step1 : Vb.W.pointsMap (φpts η) =
          stackPointsMap (Vb.W.inclusionOver B0).left (stackPointsMap factor.left η) := by
        rw [hφeq]
        exact (congrFun (ClosedSubstack.stackPointsMap_inclusionOver B0 Vb.W)
          (stackPointsMap factor.left η)).symm
      exact step1.trans (hcompFac.trans (hcompIncl.symm.trans
        (congrArg (stackPointsMap q.left)
          (congrFun (ClosedSubstack.stackPointsMap_inclusionOver A0 Wb.W) η))))
  have hle : ∀ {B0 : StackOver (Spec (CommRingCat.of K))}
      {V1 V2 : IntegralClosedSubstack B0}
      {η1 : dmFiniteTypeProperStacks.points V1.W.toStack}
      {η2 : dmFiniteTypeProperStacks.points V2.W.toStack},
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V1.W.toStack)
        η1 Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V2.W.toStack)
        η2 Set.univ →
      V1.W.pointsMap η1 = V2.W.pointsMap η2 → V1.W ≤ V2.W := by
    intro B0 V1 V2 η1 η2 hgen1 hgen2 heq
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V1.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points B0.X) :=
      dmFiniteTypeProperStacks.pointsTopology B0.X
    rw [ClosedSubstack.le_iff]
    intro Tloc y hy
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V1 (V1.W.inclusionOver B0).left V2.W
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
        Set (dmFiniteTypeProperStacks.points B0.X)) ⊆ Set.range V2.W.pointsMap :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨η2, rfl⟩)
        V2.W.pointsMap_isClosed_range
    obtain ⟨qb, hqb⟩ := hsub hmem1
    obtain ⟨b, hb⟩ := Quot.exists_rep qb
    have hmk1 : V1.W.pointsMap (show dmFiniteTypeProperStacks.points V1.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        (show dmFiniteTypeProperStacks.points B0.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) := rfl
    have hmk2 : V2.W.pointsMap qb =
        (show dmFiniteTypeProperStacks.points B0.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) := by
      rw [← hb]; rfl
    exact ClosedSubstack.mem_of_points_eq V2.W ⟨a.S, a.isSpecOfField, a.x.obj⟩
      ⟨b.S, b.isSpecOfField, b.x.obj⟩ (hmk1.symm.trans (hqb.symm.trans hmk2)) b.x.property
  obtain ⟨ηZ, hηZ⟩ := integral_points_generic Z.1
  obtain ⟨ηW, hηW, eZW⟩ := hflatgen hX' hX g' hg' W.1 Z.1 Z.2 ηZ hηZ
  obtain ⟨-, -, factorZ, -, hcommZ, hdenseZ⟩ :=
    Classical.choose_spec (reducedImageFactorization hX' hY'
      (StackOver.twoFibreProductSnd p g) hp' Z.1)
  obtain ⟨ηVZ, hηVZ, eVZ⟩ := hfactor (StackOver.twoFibreProductSnd p g) factorZ
    hcommZ hdenseZ ηZ hηZ
  have hexT : ∃ ηT : dmFiniteTypeProperStacks.points T.1.W.toStack,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        ηT Set.univ ∧
      stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap ηZ) =
        T.1.W.pointsMap ηT := by
    rw [← himg]
    exact ⟨ηVZ, hηVZ, eVZ.symm⟩
  obtain ⟨ηT, hηT, eZT⟩ := hexT
  obtain ⟨ηV, hηV, eTV⟩ := hflatgen hY' hY g hg V T.1 hT ηT hηT
  have hcommXZ : stackPointsMap p.left (W.1.W.pointsMap ηW) = V.W.pointsMap ηV := by
    let fstHom : StackInGroupoids.Hom (StackOver.twoFibreProduct p g).X X.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left
    let sndHom : StackInGroupoids.Hom (StackOver.twoFibreProduct p g).X Y'.X :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left
    have hsnd : sndHom = (StackOver.twoFibreProductSnd p g).left := rfl
    have hfst : g'.left = fstHom := hg'proj
    have hcompfst : stackPointsMap p.left ∘ stackPointsMap fstHom =
        stackPointsMap (sndHom.vcomp g.left) :=
      stackPointsMap_comp_of_iso fstHom p.left (sndHom.vcomp g.left)
        (TauCeti.Stack.twoFiberProduct.iso p.left g.left)
    have hcompsnd : stackPointsMap g.left ∘ stackPointsMap sndHom =
        stackPointsMap (sndHom.vcomp g.left) :=
      stackPointsMap_comp_of_iso sndHom g.left (sndHom.vcomp g.left) (Iso.refl _)
    exact ((congrArg (stackPointsMap p.left) eZW.symm).trans
      ((congrArg (stackPointsMap p.left)
          (congrArg (fun ψ => stackPointsMap ψ (Z.1.W.pointsMap ηZ)) hfst)).trans
        ((congrFun hcompfst (Z.1.W.pointsMap ηZ)).trans
          ((congrFun hcompsnd (Z.1.W.pointsMap ηZ)).symm.trans
            ((congrArg (stackPointsMap g.left)
                (congrArg (fun ψ => stackPointsMap ψ (Z.1.W.pointsMap ηZ)) hsnd)).trans
              ((congrArg (stackPointsMap g.left) eZT).trans eTV))))))
  obtain ⟨-, -, factorW, -, hcommW, hdenseW⟩ :=
    Classical.choose_spec (reducedImageFactorization hX hY p hp W.1)
  obtain ⟨ηV0, hηV0, eV0⟩ := hfactor p factorW hcommW hdenseW ηW hηW
  have heqpts : V.W.pointsMap ηV =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV0 :=
    hcommXZ.symm.trans eV0.symm
  have hVV0 : V = Classical.choose (reducedImageFactorization hX hY p hp W.1) :=
    integralClosedSubstack_eq_of_W_eq (le_antisymm
      (hle hηV hηV0 heqpts) (hle hηV0 hηV heqpts.symm))
  have hV0dim : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞) := by
    rw [← hVV0]; exact hV
  have hT0 : IsInverseImageComponent g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1 := by
    rw [← hVV0]; exact hT
  exact cartesianChartBranch_dimension hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
    k l W hV0dim T hT0 Z himg

end HodgeAtoms.Stack
