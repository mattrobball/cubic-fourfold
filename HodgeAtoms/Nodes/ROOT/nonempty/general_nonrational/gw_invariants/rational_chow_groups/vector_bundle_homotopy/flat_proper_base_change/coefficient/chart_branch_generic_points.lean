module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Generic-point transport in the flat base-change setup: generic points
of `Z`, `W`, `T` and of the reduced image `V` of `W` can be chosen so that
`Z` maps to `W` along `g'` and to `T` along the second projection, `W` maps
to `V` along `p`, and `T` maps to `V` along `g` (flatness gives going-down
for `g'` and `g`, and the reduced-image factorisations give the other two).
-/
@[blueprint "chart_branch_generic_points"]
theorem cartesianChartBranch_genericPoints {K : Type u} [Field K]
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
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (hT : IsInverseImageComponent g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (himg : Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1) :
    ∃ (ηZ : dmFiniteTypeProperStacks.points Z.1.W.toStack)
      (ηW : dmFiniteTypeProperStacks.points W.1.W.toStack)
      (ηT : dmFiniteTypeProperStacks.points T.1.W.toStack)
      (ηV : dmFiniteTypeProperStacks.points
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
        ηZ Set.univ ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack)
        ηW Set.univ ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        ηT Set.univ ∧
      @IsGenericPoint _
        (dmFiniteTypeProperStacks.pointsTopology
          (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack)
        ηV Set.univ ∧
      stackPointsMap g'.left (Z.1.W.pointsMap ηZ) = W.1.W.pointsMap ηW ∧
      stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap ηZ) =
        T.1.W.pointsMap ηT ∧
      stackPointsMap p.left (W.1.W.pointsMap ηW) =
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV ∧
      stackPointsMap g.left (T.1.W.pointsMap ηT) =
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV := by
  classical
  -- The points map of a closed substack is the stack points map of its inclusion.
  have pointsMap_eq : ∀ {S : StackOver (Spec (CommRingCat.of K))}
      (Wc : ClosedSubstack S.X), Wc.pointsMap =
        stackPointsMap (Wc.inclusionOver S).left := by
    intro S Wc
    funext q
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨S', hS', x⟩ := a
      have h1 : Wc.pointsMap (Quot.mk _ ⟨S', hS', x⟩) =
          Quot.mk _ ⟨S', hS', x.obj⟩ := rfl
      exact h1.trans (stackPointsMap_mk (Wc.inclusionOver S).left S' hS' x).symm
  -- A generic point maps to a generic point under a flat inverse-image component.
  have flatGeneric : ∀ {A B : StackOver (Spec (CommRingCat.of K))}
      {f : StackOver.Hom A B} {V : IntegralClosedSubstack B}
      {Zsub : IntegralClosedSubstack A}
      (hA : IsDeligneMumford A.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack A ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack A)
      (hB : IsDeligneMumford B.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack B ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack B)
      (hf : IsFlatMorphismDMStacks f.left)
      (hZc : IsInverseImageComponent f V Zsub)
      (ηZ : dmFiniteTypeProperStacks.points Zsub.W.toStack)
      (hηZ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Zsub.W.toStack)
        ηZ Set.univ),
      ∃ ηV : dmFiniteTypeProperStacks.points V.W.toStack,
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          ηV Set.univ ∧
        stackPointsMap f.left (Zsub.W.pointsMap ηZ) = V.W.pointsMap ηV := by
    intro A B f V Zsub hA hB hf hZc ηZ hηZ
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points B.X) :=
      dmFiniteTypeProperStacks.pointsTopology B.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Zsub.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Zsub.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    haveI : IsLocallyNoetherian (Spec (CommRingCat.of K)) := by infer_instance
    -- The induced map `Zsub -> V` and its map on points.
    let φ : StackInGroupoids.Hom Zsub.W.toStack B.X :=
      (Zsub.W.inclusionOver A).left.vcomp f.left
    have hφmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : Zsub.W.toStack.toSchPseudofunctor.obj T),
        V.W.objects.prop T ((φ.app T).toFunctor.obj w) :=
      fun T w => isContainedInInverseImage_apply hZc.1 T w.obj w.property
    let rlift := Zsub.W.liftOver V.W f hφmem
    have hfac : rlift.left.vcomp (V.W.inclusionOver B).left = φ :=
      V.W.lift_comp_inclusion φ hφmem
    have hZdom : ∀ (Wc : ClosedSubstack B.X), Wc ≤ V.W →
        V.W ≤ Wc ∨ ¬ IsContainedInInverseImage f.left Wc Zsub.W :=
      fun Wc hWc => flat_components_dominate hA hB f hf V Zsub hZc Wc hWc
    obtain ⟨gφ, hgφcont, hgφ⟩ := exists_continuous_points_map_mk φ
    obtain ⟨ιV, hιV, hιVmk⟩ := V.W.exists_isClosedEmbedding_points
    have hιeq : ιV = V.W.pointsMap := by
      funext q
      induction q using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, y⟩ := a
        exact hιVmk ⟨S, hS, y⟩
    -- The image of the generic point of `Zsub` in `|B|`; its closure is the integral `Wc` below.
    let C : Set (dmFiniteTypeProperStacks.points B.X) := closure ({gφ ηZ} : Set _)
    have hC : ∀ x, gφ x ∈ C := by
      intro x
      have h := image_closure_subset_closure_image (s := {ηZ}) hgφcont
      rw [Set.image_singleton, hηZ.def] at h
      exact h (Set.mem_image_of_mem gφ (Set.mem_univ x))
    obtain ⟨Wc, hWc⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible B hB C
      isClosed_closure isIrreducible_singleton.closure
    have hZW : IsContainedInInverseImage f.left Wc.W Zsub.W := by
      refine (isContainedInInverseImage_iff _ _ _).mpr fun T x hx =>
        (inverseImage_prop_iff f.left Wc.W.objects T x).mpr ?_
      exact IntegralClosedSubstack.map_mem_of_fieldPoints Zsub φ Wc.W (fun a =>
        (hWc ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr
          (hgφ a ▸ hC (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩))) T ⟨x, hx⟩
    obtain ⟨⟨L1, hL1, a⟩, haη⟩ := Quot.exists_rep (show StackPoints Zsub.W.toStack from ηZ)
    let b : V.W.toStack.toSchPseudofunctor.obj (.mk (op L1)) :=
      (rlift.left.app ⟨op L1⟩).toFunctor.obj a
    have hb : b.obj = (φ.app ⟨op L1⟩).toFunctor.obj a :=
      congrArg (fun ψ : StackInGroupoids.Hom Zsub.W.toStack B.X =>
        (ψ.app ⟨op L1⟩).toFunctor.obj a) hfac
    let v1 : dmFiniteTypeProperStacks.points V.W.toStack := Quot.mk _ ⟨L1, hL1, b⟩
    have hv1 : ιV v1 = gφ ηZ := by
      refine (hιVmk ⟨L1, hL1, b⟩).trans ?_
      refine Eq.trans ?_ ((hgφ ⟨L1, hL1, a⟩).symm.trans (congrArg gφ haη))
      exact congrArg (fun y => (Quot.mk _ ⟨L1, hL1, y⟩ : StackPoints B.X)) hb
    have hCV : C ⊆ Set.range ιV :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨v1, hv1⟩) hιV.isClosed_range
    have hWV : Wc.W ≤ V.W := by
      refine ClosedSubstack.le_iff.mpr fun T x hx =>
        IntegralClosedSubstack.map_mem_of_fieldPoints Wc (Wc.W.inclusionOver B).left V.W
          (fun c => ?_) T ⟨x, hx⟩
      obtain ⟨q, hq⟩ := hCV ((hWc ⟨c.S, c.isSpecOfField, c.x.obj⟩).mp c.x.property)
      obtain ⟨⟨S, hS, d⟩, hd⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
      exact V.W.mem_of_points_eq ⟨c.S, c.isSpecOfField, c.x.obj⟩ ⟨S, hS, d.obj⟩
        (hq.symm.trans ((congrArg ιV hd.symm).trans (hιVmk ⟨S, hS, d⟩))) d.property
    have hVW : V.W ≤ Wc.W := (hZdom Wc.W hWV).resolve_right (fun h => h hZW)
    -- Flat domination: the image of the generic point of `Zsub` is the generic point of `V`.
    have hv1gen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        v1 Set.univ := by
      rw [IsGenericPoint, hιV.isEmbedding.closure_eq_preimage_closure_image,
        Set.image_singleton, hv1]
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨⟨S, hS, d⟩, hd⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
      have hq : ιV q ∈ C := by
        rw [(congrArg ιV hd.symm).trans (hιVmk ⟨S, hS, d⟩)]
        exact (hWc ⟨S, hS, d.obj⟩).mp (ClosedSubstack.le_iff.mp hVW _ _ d.property)
      exact hq
    refine ⟨v1, hv1gen, ?_⟩
    have hφeq : gφ = stackPointsMap φ := by
      funext q
      induction q using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, y⟩ := a
        exact (hgφ ⟨S, hS, y⟩).trans (stackPointsMap_mk φ S hS y).symm
    have hcomp : stackPointsMap f.left
          (stackPointsMap (Zsub.W.inclusionOver A).left ηZ) =
        stackPointsMap φ ηZ :=
      congrFun (stackPointsMap_comp_of_iso (Zsub.W.inclusionOver A).left
        f.left φ (Iso.refl _)) ηZ
    rw [pointsMap_eq Zsub.W, hcomp, ← hφeq, ← hv1, hιeq]
  -- A generic point maps to a generic point under a map with dense points image.
  have denseGeneric : ∀ {C D : StackInGroupoids.{u}}
      (φ : StackInGroupoids.Hom C D),
      @Dense (dmFiniteTypeProperStacks.points D)
        (dmFiniteTypeProperStacks.pointsTopology D)
        {y | ∃ a : StackFieldPoint C.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points D from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} →
      ∀ (ηC : dmFiniteTypeProperStacks.points C),
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology C) ηC Set.univ →
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D)
          (stackPointsMap φ ηC) Set.univ := by
    intro C D φ hdense ηC hηC
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points C) :=
      dmFiniteTypeProperStacks.pointsTopology C
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points D) :=
      dmFiniteTypeProperStacks.pointsTopology D
    obtain ⟨fpts, hfcont, hfmk⟩ := exists_continuous_points_map_mk φ
    have hfEq : fpts = stackPointsMap φ := by
      funext q
      induction q using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, y⟩ := a
        exact (hfmk ⟨S, hS, y⟩).trans (stackPointsMap_mk φ S hS y).symm
    have hsub : {y | ∃ a : StackFieldPoint C.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points D from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ⊆
        closure ({fpts ηC} : Set (dmFiniteTypeProperStacks.points D)) := by
      rintro y ⟨a, rfl⟩
      have h := image_closure_subset_closure_image
        (s := ({ηC} : Set (dmFiniteTypeProperStacks.points C))) hfcont
      rw [Set.image_singleton, hηC.def] at h
      have hmem := h (Set.mem_image_of_mem fpts
        (Set.mem_univ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
          dmFiniteTypeProperStacks.points C)))
      rwa [hfmk a] at hmem
    show closure ({stackPointsMap φ ηC} :
      Set (dmFiniteTypeProperStacks.points D)) = Set.univ
    rw [← hfEq]
    apply Set.Subset.antisymm (Set.subset_univ _)
    have hcl := closure_mono hsub
    rw [hdense.closure_eq, closure_closure] at hcl
    exact hcl
  obtain ⟨T0, hT0⟩ := T
  set VZ := Classical.choose (reducedImageFactorization hX' hY'
    (StackOver.twoFibreProductSnd p g) hp' Z.1) with hVZdef
  subst himg
  obtain ⟨ηZ, hηZ⟩ := integral_points_generic Z.1
  obtain ⟨ηW, hηW, eZW⟩ := flatGeneric hX' hX hg' Z.2 ηZ hηZ
  obtain ⟨_hWprops, _hVprops, factorW, _hproperW, ⟨eFacW⟩, hfacDenseW⟩ :=
    Classical.choose_spec (reducedImageFactorization hX hY p hp W.1)
  obtain ⟨_hZprops, _hVZprops, factorZ, _hproperZ, ⟨eFacZ⟩, hfacDenseZ⟩ :=
    Classical.choose_spec (reducedImageFactorization hX' hY'
      (StackOver.twoFibreProductSnd p g) hp' Z.1)
  have hηV1 : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack)
      (stackPointsMap factorW.left ηW) Set.univ :=
    denseGeneric factorW.left hfacDenseW ηW hηW
  have hηT : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology VZ.W.toStack)
      (stackPointsMap factorZ.left ηZ) Set.univ :=
    denseGeneric factorZ.left hfacDenseZ ηZ hηZ
  have eWV : stackPointsMap p.left (W.1.W.pointsMap ηW) =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap
        (stackPointsMap factorW.left ηW) := by
    have hcompFac := congrFun (stackPointsMap_comp_of_iso factorW.left
      ((Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.inclusionOver Y).left
      ((W.1.W.inclusionOver X).left.vcomp p.left) eFacW) ηW
    have hcompIncl := congrFun (stackPointsMap_comp_of_iso
      (W.1.W.inclusionOver X).left p.left
      ((W.1.W.inclusionOver X).left.vcomp p.left) (Iso.refl _)) ηW
    simp only [Function.comp_apply] at hcompFac hcompIncl
    rw [pointsMap_eq W.1.W,
      pointsMap_eq (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W]
    exact hcompIncl.trans hcompFac.symm
  have eZT : stackPointsMap (StackOver.twoFibreProductSnd p g).left
        (Z.1.W.pointsMap ηZ) =
      VZ.W.pointsMap (stackPointsMap factorZ.left ηZ) := by
    have hcompFac := congrFun (stackPointsMap_comp_of_iso factorZ.left
      (VZ.W.inclusionOver Y').left
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (StackOver.twoFibreProductSnd p g).left) eFacZ) ηZ
    have hcompIncl := congrFun (stackPointsMap_comp_of_iso
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      (StackOver.twoFibreProductSnd p g).left
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (StackOver.twoFibreProductSnd p g).left) (Iso.refl _)) ηZ
    simp only [Function.comp_apply] at hcompFac hcompIncl
    rw [pointsMap_eq Z.1.W, pointsMap_eq VZ.W]
    exact hcompIncl.trans hcompFac.symm
  obtain ⟨ηV', hηV', eTV'⟩ :=
    flatGeneric hY' hY hg hT (stackPointsMap factorZ.left ηZ) hηT
  have hηVeq : ηV' = stackPointsMap factorW.left ηW :=
    stackPoints_generic_eq_qs_base
      ((Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStackOver Y)
      (closedSubstack_inherits_stack_properties Y _) _ _ hηV' hηV1
  have eTV : stackPointsMap g.left (VZ.W.pointsMap (stackPointsMap factorZ.left ηZ)) =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap
        (stackPointsMap factorW.left ηW) :=
    eTV'.trans (congrArg _ hηVeq)
  exact ⟨ηZ, ηW, stackPointsMap factorZ.left ηZ, stackPointsMap factorW.left ηW,
    hηZ, hηW, hηT, hηV1, eZW, eZT, eWV, eTV⟩

end HodgeAtoms.Stack
