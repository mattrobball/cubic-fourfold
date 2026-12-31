module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

/-- The projective cycle class of the whole-stack fundamental class of a smooth projective
`Y` is the rational fundamental class. -/
@[blueprint "point_eval_fundamental_class_eq_rational_fundamental_class"]
theorem pointEvalFundamentalClass_eq_rationalFundamentalClass
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap] [IsLocallyNoetherian Y.over.left]
    [LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ))] :
    let YStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    projectiveCycleClass Y.over (d : ℤ)
        (LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left (d : ℤ)).choose.toAddMonoidHom.toIntLinearMap
          (closedSubstackFundamentalChowClass YStack (schemeStackOver_dm_ft Y.over)
            (top_isClosedSubstack YStack.X).choose (d : ℤ))) =
      rationalFundamentalClass d Y.over := by
  classical
  intro YStack
  let : Y.over.left.Over (Spec (.of ℂ)) := ⟨Y.over.hom⟩
  have : LocallyOfFiniteType (Y.over.left ↘ Spec (.of ℂ)) :=
    (inferInstance : LocallyOfFiniteType Y.over.hom)
  have : IsLocallyNoetherian Y.over.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y.over.hom
  let TY := TopCat.of (ComplexPoint Y.over)
  let fundamentalZ := Classical.choose (ExistsUnique.exists
    (analytic_manifold_orientation_fundamental_class d Y.over).2.2.2)
  let fundamentalQ :=
    (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 TY (2 * d) fundamentalZ
  have hFund :
      projectiveCycleClass Y.over (d : ℤ)
          (LinearMap.lTensor ℚ
            (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left (d : ℤ)).choose.toAddMonoidHom.toIntLinearMap
            (closedSubstackFundamentalChowClass YStack (schemeStackOver_dm_ft Y.over)
              (top_isClosedSubstack YStack.X).choose (d : ℤ))) =
        fundamentalQ := by
    let eY := (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left (d : ℤ)).choose
    set hY := schemeStackOver_dm_ft Y.over
    set wholeY := (top_isClosedSubstack YStack.X).choose
    have hWholeVal : wholeY.objects.prop = fun _ _ => ⊤ := (top_isClosedSubstack YStack.X).choose_spec
    set φ : Y.scheme → StackPoints YStack.X :=
      StackPoints.ofScheme (Pseudofunctor.StrongTrans.id YStack.X.toSchPseudofunctor)
    have hφ_homeo : IsHomeomorph φ := isHomeomorph_stackPointsOfScheme_id Y.scheme
    let eφ : Y.scheme ≃ₜ StackPoints YStack.X := hφ_homeo.homeomorph
    have heφ_apply : ∀ y : Y.scheme, eφ y = φ y := fun _ => rfl
    have hStackIrr : IsIrreducible (Set.univ : Set (StackPoints YStack.X)) := by
      have hYirr : IsIrreducible (Set.univ : Set Y.scheme) := IrreducibleSpace.isIrreducible_univ _
      have hImg := hYirr.image eφ eφ.continuous.continuousOn
      simpa [Set.image_univ, eφ.surjective.range_eq] using hImg
    have hex := fun (T : Set (StackPoints YStack.X)) (h₁ : IsClosed T) (h₂ : IsIrreducible T) =>
      exists_integralClosedSubstack_of_isClosed_of_isIrreducible YStack hY T h₁ h₂
    obtain ⟨V, hV⟩ := hex Set.univ isClosed_univ hStackIrr
    have hVW : V.W = wholeY := by
      apply le_antisymm
      · intro T z _
        rw [hWholeVal]
        trivial
      · intro T z _
        exact ClosedSubstack.map_mem_of_isReduced_of_fieldPoints
          (Pseudofunctor.StrongTrans.id (schemeStack Y.scheme).toSchPseudofunctor) V.W
          (fun S hS g => (hV ⟨S, hS, g⟩).2 trivial) T z
    have hVval : V.W.objects.prop = ⊤ := by
      rw [hVW]
      exact hWholeVal
    have hVmem : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (w : (schemeStack Y.scheme).toSchPseudofunctor.obj T),
        V.W.objects.prop T (((Pseudofunctor.StrongTrans.id (schemeStack Y.scheme).toSchPseudofunctor).app T).toFunctor.obj w) := by
      intro T w
      rw [hVval]
      trivial
    let p_id : StackInGroupoids.Hom (schemeStack Y.scheme) V.W.toStack :=
      V.W.lift (Pseudofunctor.StrongTrans.id (schemeStack Y.scheme).toSchPseudofunctor) hVmem
    have hIdRep : ∀ (P : MorphismProperty Scheme.{0}) (U : Scheme.{0}),
        (∀ T : Scheme.{0}, P (𝟙 T)) →
        IsRepresentableWith (HoldsViaSome P)
          (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) := by
      intro P U hPid
      have hgpd : IsGroupoidValued (schemeStack U).toSchPseudofunctor :=
        fun T => isGroupoid (CategoryTheory.yoneda.obj U) T
      refine ⟨hgpd, hgpd, fun T t => ?_⟩
      let g : T ⟶ U := CategoryTheory.yoneda.preimage (homOfStrongTrans t)
      have hg : CategoryTheory.yoneda.map g = homOfStrongTrans t := CategoryTheory.yoneda.map_preimage _
      have hid_hom : homOfStrongTrans
          (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) =
          𝟙 (CategoryTheory.yoneda.obj U) := by
        ext b x
        rfl
      have hp : IsPullback (CategoryTheory.yoneda.map g) (CategoryTheory.yoneda.map (𝟙 T))
          (homOfStrongTrans (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor))
          (homOfStrongTrans t) := by
        rw [hid_hom, ← hg, CategoryTheory.yoneda.map_id]
        exact IsPullback.of_vert_isIso ⟨by simp⟩
      obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq
        (X := Spaces.AlgSpace.ofScheme.obj U) (Y := Spaces.AlgSpace.ofScheme.obj U)
        (m := Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) (t := t)
        (Spaces.IsAlgebraicSpace.yoneda_obj T) hp
      let e : CategoryTheory.yoneda.obj T ≅ R.space := (eqToIso he).symm
      let π : EtalePresentation R.space :=
        ⟨T, e.hom, (Spaces.EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
      refine ⟨R, π, ?_⟩
      have hcomp : π.a ≫ R.toBase = CategoryTheory.yoneda.map (𝟙 T) := by
        rw [htoBase]
        simp [π, e]
      change P (CategoryTheory.yoneda.preimage (π.a ≫ R.toBase))
      rw [hcomp, CategoryTheory.yoneda.preimage_map]
      exact hPid T
    have hIdEt : IsRepresentableWith (HoldsViaSome @Etale)
        (Pseudofunctor.StrongTrans.id (schemeStack Y.scheme).toSchPseudofunctor) :=
      hIdRep @Etale Y.scheme (fun _ => inferInstance)
    have hIdSurj : IsRepresentableWith (HoldsViaSome @Surjective)
        (Pseudofunctor.StrongTrans.id (schemeStack Y.scheme).toSchPseudofunctor) :=
      hIdRep @Surjective Y.scheme (fun _ => inferInstance)
    have hI : (V.W.objects : YStack.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      V.W.isClosedUnderMapObj
    have hp_et : IsRepresentableWith (HoldsViaSome @Etale) p_id :=
      (closedSubstackTop_repIff hI hVval (V.W.lift_comp_inclusion _ hVmem).symm _).mp hIdEt
    have hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p_id :=
      (closedSubstackTop_repIff hI hVval (V.W.lift_comp_inclusion _ hVmem).symm _).mp hIdSurj
    have hYdim : topologicalKrullDim Y.scheme = (d : WithBot ℕ∞) := by
      rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
      exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Y.structureMap) (d := d)
    have hVdim : V.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) := by
      rw [← V.dimension_eq_atlas Y.scheme p_id hp_et hp_surj, hYdim]
      rfl
    let V' : {W : IntegralClosedSubstack YStack //
        W.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)} :=
      ⟨V, hVdim, Int.natCast_nonneg d⟩
    set α := (closedSubstackFundamentalCycle_existsUnique YStack hY wholeY (d : ℤ)).exists.choose
    have hα : IsClosedSubstackFundamentalCycle YStack hY wholeY (d : ℤ) α :=
      (closedSubstackFundamentalCycle_existsUnique YStack hY wholeY (d : ℤ)).exists.choose_spec
    have hMax_iff : ∀ Z : {W : IntegralClosedSubstack YStack //
        W.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)},
        (Z.1.W ≤ wholeY ∧ ∀ W' : IntegralClosedSubstack YStack,
          W'.W ≤ wholeY → Z.1.W ≤ W'.W → W'.W ≤ Z.1.W) ↔ Z = V' := by
      intro Z
      constructor
      · rintro ⟨hZle, hZmax⟩
        have hVWle : V.W ≤ wholeY := le_of_eq hVW
        have hZleV : Z.1.W ≤ V.W := by rw [hVW]; exact hZle
        have hVleZ : V.W ≤ Z.1.W := hZmax V hVWle hZleV
        have hW_eq : Z.1.W = V.W := le_antisymm hZleV hVleZ
        apply Subtype.ext
        rcases Z with ⟨⟨s₁, f₁, d₁, W₁, irr₁, ex₁, red₁, dim₁, hdim₁⟩, _, _⟩
        rcases V with ⟨s₂, f₂, d₂, W₂, irr₂, ex₂, red₂, dim₂, hdim₂⟩
        simp only at hW_eq
        subst hW_eq
        obtain ⟨U, p, he, hs⟩ := ex₁
        obtain rfl : dim₁ = dim₂ := (hdim₁ U p he hs).symm.trans (hdim₂ U p he hs)
        rfl
      · rintro rfl
        refine ⟨le_of_eq hVW, fun W' hW' _ => ?_⟩
        rw [hVW]
        exact hW'
    have hp_comp : p_id.vcomp (V.W.inclusionOver YStack).left =
        Pseudofunctor.StrongTrans.id YStack.X.toSchPseudofunctor :=
      V.W.lift_comp_inclusion _ hVmem
    have hα_eq : α = Finsupp.single V' (1 : ℚ) := by
      ext Z
      by_cases hZ : Z = V'
      · subst hZ
        rw [Finsupp.single_eq_same]
        have hMax : V'.1.W ≤ wholeY ∧ ∀ W' : IntegralClosedSubstack YStack,
            W'.W ≤ wholeY → V'.1.W ≤ W'.W → W'.W ≤ V'.1.W := (hMax_iff V').2 rfl
        have hWholeMem : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
            (w : (schemeStack Y.scheme).toSchPseudofunctor.obj T),
            wholeY.objects.prop T (((Pseudofunctor.StrongTrans.id (schemeStack Y.scheme).toSchPseudofunctor).app T).toFunctor.obj w) := by
          intro T w
          rw [hWholeVal]
          trivial
        let p_whole : StackInGroupoids.Hom (schemeStack Y.scheme) wholeY.toStack :=
          wholeY.lift (Pseudofunctor.StrongTrans.id (schemeStack Y.scheme).toSchPseudofunctor) hWholeMem
        have hIwhole : (wholeY.objects : YStack.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
          wholeY.isClosedUnderMapObj
        have hpw_et : IsRepresentableWith (HoldsViaSome @Etale) p_whole :=
          (closedSubstackTop_repIff hIwhole hWholeVal (wholeY.lift_comp_inclusion _ hWholeMem).symm _).mp hIdEt
        have hpw_surj : IsRepresentableWith (HoldsViaSome @Surjective) p_whole :=
          (closedSubstackTop_repIff hIwhole hWholeVal (wholeY.lift_comp_inclusion _ hWholeMem).symm _).mp hIdSurj
        have hgen_mem : genericPoint Y.scheme ∈ genericPoints Y.scheme := by
          rw [genericPoints_eq_singleton]
          rfl
        let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology V.W.toStack
        let : TopologicalSpace (dmFiniteTypeProperStacks.points YStack.X) :=
          dmFiniteTypeProperStacks.pointsTopology YStack.X
        obtain ⟨ι, hι, hιmk⟩ := ClosedSubstack.exists_isClosedEmbedding_points V.W
        have hι_comp : ∀ s : Y.scheme, ι (StackPoints.ofScheme p_id s) = φ s := by
          intro s
          have h1 : ι (StackPoints.ofScheme p_id s) =
              StackPoints.ofScheme (p_id.vcomp (V.W.inclusionOver YStack).left) s :=
            hιmk ⟨Spec (Y.scheme.residueField s),
              ⟨Y.scheme.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩
          rw [h1, hp_comp]
          rfl
        have hgen_V : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
            (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack Y.scheme p_id (genericPoint Y.scheme))
            Set.univ := by
          show closure ({StackPoints.ofScheme p_id (genericPoint Y.scheme)} : Set (dmFiniteTypeProperStacks.points V.W.toStack)) =
            Set.univ
          apply Set.eq_univ_of_forall
          intro x
          have hcl_Y : closure ({genericPoint Y.scheme} : Set Y.scheme) = Set.univ :=
            genericPoint_spec Y.scheme
          have hcl_stack : closure ({φ (genericPoint Y.scheme)} : Set (StackPoints YStack.X)) = Set.univ := by
            have h := eφ.image_closure ({genericPoint Y.scheme} : Set Y.scheme)
            rw [hcl_Y, Set.image_univ, eφ.surjective.range_eq] at h
            simpa [heφ_apply] using h.symm
          have hcl_img : ι '' closure ({StackPoints.ofScheme p_id (genericPoint Y.scheme)} :
              Set (dmFiniteTypeProperStacks.points V.W.toStack)) = Set.univ := by
            have himg : ι '' ({StackPoints.ofScheme p_id (genericPoint Y.scheme)} :
                Set (dmFiniteTypeProperStacks.points V.W.toStack)) =
                {φ (genericPoint Y.scheme)} := by
              ext z
              constructor
              · rintro ⟨w, hw, rfl⟩
                rw [Set.mem_singleton_iff.mp hw]
                exact Set.mem_singleton_iff.mpr (hι_comp (genericPoint Y.scheme))
              · intro hz
                rw [Set.mem_singleton_iff.mp hz]
                exact ⟨StackPoints.ofScheme p_id (genericPoint Y.scheme), rfl,
                  hι_comp (genericPoint Y.scheme)⟩
            rw [← hι.closure_image_eq, himg]
            exact hcl_stack
          have hmem : ι x ∈ ι '' closure ({StackPoints.ofScheme p_id (genericPoint Y.scheme)} :
              Set (dmFiniteTypeProperStacks.points V.W.toStack)) := by
            rw [hcl_img]
            trivial
          obtain ⟨y, hy, hyx⟩ := hmem
          rwa [← hι.injective hyx]
        have hpt_eq : dmFiniteTypeProperStacks.pointOfScheme YStack.X Y.scheme
              (p_id.vcomp (V.W.inclusionOver YStack).left) (genericPoint Y.scheme) =
            dmFiniteTypeProperStacks.pointOfScheme YStack.X Y.scheme
              (p_whole.vcomp (wholeY.inclusionOver YStack).left) (genericPoint Y.scheme) := by
          have h2 : p_whole.vcomp (wholeY.inclusionOver YStack).left =
              Pseudofunctor.StrongTrans.id YStack.X.toSchPseudofunctor :=
            wholeY.lift_comp_inclusion _ hWholeMem
          exact congrArg (fun f => dmFiniteTypeProperStacks.pointOfScheme YStack.X Y.scheme f (genericPoint Y.scheme))
            (hp_comp.trans h2.symm)
        have hEval := ((hα V').1 hMax).2 Y.scheme inferInstance p_whole (genericPoint Y.scheme)
          hpw_et hpw_surj ⟨hgen_mem, Y.scheme, p_id, genericPoint Y.scheme, hgen_V, hpt_eq⟩
        rw [hEval]
        have hlen1 : Module.length (Scheme.functionField Y.scheme) (Scheme.functionField Y.scheme) = 1 := by
          rw [Module.length_eq_one_iff]
          infer_instance
        have hlen : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle Y.scheme inferInstance)
            (genericPoint Y.scheme) = 1 := by
          simp only [SchemeFundamentalCyclePreparation.genericComponentLengthCycle]
          change (if h : genericPoint Y.scheme ∈ genericPoints Y.scheme then
            ((Module.length (Y.scheme.presheaf.stalk (genericPoint Y.scheme))
              (Y.scheme.presheaf.stalk (genericPoint Y.scheme))).toNat : ℤ) else 0) = 1
          rw [dite_eq_left_of_eq_true (eq_true hgen_mem)]
          change ((Module.length (Scheme.functionField Y.scheme)
            (Scheme.functionField Y.scheme)).toNat : ℤ) = 1
          rw [hlen1]
          rfl
        rw [hlen]
        norm_num
      · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hZ)]
        exact (hα Z).2 (fun hM => hZ ((hMax_iff Z).1 hM))
    have hClosedClass : closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ) =
        (rationalChowQuotientComparison YStack hY (d : ℤ)).exists.choose
          (Submodule.Quotient.mk (Finsupp.single V' (1 : ℚ))) := by
      unfold closedSubstackFundamentalChowClass
      rw [← hα_eq]
    rw [hClosedClass]
    obtain ⟨ξ, α_stack, hξ, hα_stack, hQuot⟩ :=
      (rationalChowQuotientComparison YStack hY (d : ℤ)).exists.choose_spec.2
        V' Y.scheme p_id hp_et hp_surj
    rw [hQuot]
    have hξ_univ : closure ({ξ} : Set (StackPoints YStack.X)) = Set.univ := by
      rw [hξ, hp_comp]
      exact eφ.surjective.range_eq
    have hξ_eq : ξ = φ (genericPoint Y.scheme) := by
      let y₀ := eφ.symm ξ
      have hy₀_cl : closure ({y₀} : Set Y.scheme) = Set.univ := by
        have h := eφ.symm.image_closure ({ξ} : Set (StackPoints YStack.X))
        simpa [hξ_univ, Set.image_univ, eφ.symm.surjective.range_eq] using h.symm
      have hy₀_eq : y₀ = genericPoint Y.scheme :=
        (IsGenericPoint.eq hy₀_cl (genericPoint_spec Y.scheme))
      calc ξ = eφ y₀ := (eφ.apply_symm_apply ξ).symm
        _ = eφ (genericPoint Y.scheme) := congrArg eφ hy₀_eq
        _ = φ (genericPoint Y.scheme) := rfl
    have hYdim' : topologicalKrullDim Y.over.left = (d : WithBot ℕ∞) := hYdim
    have hgen_dim : genericPoint Y.over.left ∈
        TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Y.over.left (d : ℤ) := by
      have h0 : Order.coheight (genericPoint Y.over.left) = 0 :=
        Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
      have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
        (genericPoint Y.over.left)
      rw [h0, hYdim'] at hsum
      have hht : Order.height (genericPoint Y.over.left) = d := by
        have hsum' : ((Order.height (genericPoint Y.over.left) : ℕ∞) : WithBot ℕ∞) =
            ((d : ℕ∞) : WithBot ℕ∞) := by simpa using hsum
        exact WithBot.coe_injective hsum'
      exact TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨d, hht, rfl⟩
    let β : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Y.over.left (d : ℤ) :=
      ⟨Function.locallyFinsuppWithin.single (genericPoint Y.over.left) 1, by
        rw [TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff]
        intro x hx
        by_cases hxeq : x = genericPoint Y.over.left
        · rwa [hxeq]
        · exfalso
          have h0 : Function.locallyFinsuppWithin.single (genericPoint Y.over.left) (1 : ℤ) x = 0 := by
            rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right hxeq]
          exact hx h0⟩
    have hβ_spec : ∀ y : Y.over.left, (β : AlgebraicCycle Y.over.left ℤ) y =
        (α_stack : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack Y.over.left))) ℤ)
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack Y.over.left).toSchPseudofunctor) y) := by
      intro y
      rw [hα_stack, hξ_eq]
      show Function.locallyFinsuppWithin.single (genericPoint Y.over.left) 1 y =
        Function.locallyFinsuppWithin.single (φ (genericPoint Y.scheme)) 1 (φ y)
      simp only [Function.locallyFinsuppWithin.single_apply]
      have hiff : φ y = φ (genericPoint Y.scheme) ↔ y = genericPoint Y.over.left :=
        eφ.injective.eq_iff
      simp [hiff]
    have heY_val : eY (ChowGroup.cycleClass α_stack) = TauCeti.AlgebraicGeometry.Chow.cycleClass β :=
      (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left (d : ℤ)).choose_spec α_stack β hβ_spec
    have hlTensor : LinearMap.lTensor ℚ eY.toAddMonoidHom.toIntLinearMap
        ((1 : ℚ) ⊗ₜ[ℤ] ChowGroup.cycleClass α_stack) =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass β := by
      rw [LinearMap.lTensor_tmul]
      exact congrArg ((1 : ℚ) ⊗ₜ[ℤ] ·) heY_val
    change projectiveCycleClass Y.over (d : ℤ)
        (LinearMap.lTensor ℚ eY.toAddMonoidHom.toIntLinearMap
          ((1 : ℚ) ⊗ₜ[ℤ] ChowGroup.cycleClass α_stack)) = fundamentalQ
    rw [hlTensor]
    let idY : Y.over ⟶ Y.over := 𝟙 Y.over
    have : IsProjective idY.left := by
      let A := MvPolynomial (Fin 1) (ULift.{0} ℤ)
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) (ULift.{0} ℤ)
      let _ := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ULift.{0} ℤ)
      let f : A →+* Y.over.left.presheaf.obj (Opposite.op ⊤) :=
        MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) (fun _ => 1)
      have hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤ := by
        apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
        have hX : MvPolynomial.X (0 : Fin 1) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
          HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (by decide : 0 < (1 : ℕ))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 1))
        have h := Ideal.mem_map_of_mem f hX
        have hfX : f (MvPolynomial.X (0 : Fin 1)) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
        rw [hfX] at h
        exact h
      let j := AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 f hf
      let k : Y.over.left ⟶ _root_.ProjectiveSpace (Fin 1) Y.over.left :=
        pullback.lift (𝟙 Y.over.left) j (by simp)
      have hk : k ≫ ProjectiveSpace.toBase (Fin 1) Y.over.left = 𝟙 Y.over.left :=
        pullback.lift_fst _ _ _
      have : AlgebraicGeometry.IsClosedImmersion (k ≫ ProjectiveSpace.toBase (Fin 1) Y.over.left) := by
        rw [hk]; infer_instance
      have : AlgebraicGeometry.IsClosedImmersion k :=
        IsClosedImmersion.of_comp k (ProjectiveSpace.toBase (Fin 1) Y.over.left)
      exact ⟨⟨{ ambientDimension := 0, immersion := k, immersion_toBase := hk }⟩⟩
    have hPushId : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward idY.left β = β := by
      apply Subtype.ext
      ext y
      exact TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply β y
    have hBirId : Scheme.BirationalOver idY.left (𝟙 Y.over.left) :=
      Scheme.Hom.birationalOver (𝟙 Y.over.left) (𝟙 Y.over.left) (𝟙 Y.over.left) (Category.comp_id _)
    have hSpec := (Classical.choose_spec rationalEquivalenceAndProperPushforward Y.over Y.over d
      idY 1 (TauCeti.AlgebraicGeometry.Chow.cycleClass β)).2
      Y.over Y.over d idY hYdim β rfl Y.over idY hBirId
    rw [projectiveCycleClass_ofNat, ← hPushId, hSpec]
    simp only [resolvedCycleCandidate, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_smul]
    have hMapId : TopCat.ofHom (AlgebraicGeometry.Point.continuousMap
        (𝟙 Y.over ≫ 𝟙 Y.over)) = 𝟙 TY := by
      ext x
      rfl
    rw [hMapId]
    change (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * d)).obj
      (ModuleCat.of ℚ ℚ)).map (𝟙 TY)).hom fundamentalQ = fundamentalQ
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [rationalFundamentalClass_eq_analytic_orientation]
  exact hFund

end HodgeAtoms
